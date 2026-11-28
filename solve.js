// Fast drop-in for makefun-diff 1.0.0 (make.fun's own line diff, MIT, derived from
// jsdiff 9.0.0). run(input) returns exactly makefun-diff's patch of { old, new } as one
// string. Same rule, faster engine: lines are interned to integer ids once per case,
// the Myers greedy search runs on Int32Array V-snapshots (no per-path objects, no
// linked-list history), and the edit script is rebuilt by backtracking the snapshots.
// Tie-breaks, edge behaviour and hunk layout follow the reference exactly:
// deletion wins a tie, no edge diagonal is pruned, a move never passes either text's
// end, snakes follow every run of equal lines, hunks show 3 context lines and merge
// runs at most 6 kept lines apart, and a line with no trailing newline is written
// with one and followed by a '%' line.

const KEEP = 0;
const DEL = 1;
const INS = 2;
const CONTEXT = 3;
const NO_PATH = -2;

/** Tokenize a text into line ids, interning each distinct line (with its '\n', or
 *  without it for a last line that ends the text) in the shared table. */
function tokenize(text, map, texts) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const count = last + (parts[last] !== '' ? 1 : 0);
  const ids = new Int32Array(count);
  let j = 0;
  for (let i = 0; i < last; i++) {
    const line = parts[i] + '\n';
    let id = map.get(line);
    if (id === undefined) {
      id = texts.length;
      map.set(line, id);
      texts.push(line);
    }
    ids[j++] = id;
  }
  if (parts[last] !== '') {
    const line = parts[last];
    let id = map.get(line);
    if (id === undefined) {
      id = texts.length;
      map.set(line, id);
      texts.push(line);
    }
    ids[j++] = id;
  }
  return ids;
}

/**
 * The edit script of the middle slices A[a0..a1) into B[b0..b1) as runs
 * [{ kind, count }], in order. Myers's greedy search with the reference's exact
 * tie-break (deletion when both candidates reach the same point) and edge rules,
 * run forward over Int32Array snapshots of the furthest x per diagonal, then
 * backtracked from the first depth that reaches both ends.
 */
function myersRuns(A, B, a0, a1, b0, b1) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0 && m === 0) return [];
  // Vs[d] is the post-snake x (last old line consumed, -1 for none) per diagonal
  // k = -d..d step 2, at index (k + d) / 2; NO_PATH where no path reaches.
  const Vs = [];
  let V = new Int32Array(1);
  let x = -1;
  let y = -1;
  while (x + 1 < n && y + 1 < m && A[a0 + x + 1] === B[b0 + y + 1]) {
    x++;
    y++;
  }
  V[0] = x;
  Vs.push(V);
  let D = 0;
  let kEnd = 0;
  if (x + 1 < n || y + 1 < m) {
    outer: for (let d = 1; d <= n + m; d++) {
      V = new Int32Array(d + 1);
      const Vp = Vs[d - 1];
      const vpLen = Vp.length;
      for (let k = -d, j = 0; k <= d; k += 2, j++) {
        // Predecessor diagonals k-1 and k+1 at depth d-1 sit at indices j-1 and j.
        const xDel = j - 1 >= 0 ? Vp[j - 1] : NO_PATH;
        const xIns = j < vpLen ? Vp[j] : NO_PATH;
        const canDel = xDel !== NO_PATH && xDel + 1 < n;
        const canIns = xIns !== NO_PATH && xIns - k < m;
        if (!canDel && !canIns) {
          V[j] = NO_PATH;
          continue;
        }
        let xx;
        if (canDel && (!canIns || xDel + 1 >= xIns)) xx = xDel + 1;
        else xx = xIns;
        let yy = xx - k;
        while (xx + 1 < n && yy + 1 < m && A[a0 + xx + 1] === B[b0 + yy + 1]) {
          xx++;
          yy++;
        }
        V[j] = xx;
        if (xx + 1 >= n && yy + 1 >= m) {
          D = d;
          kEnd = k;
          break outer;
        }
      }
      Vs.push(V);
    }
  }
  // Backtrack from (D, kEnd) at the ends of both texts, recomputing each depth's
  // move with the same choice the forward pass made.
  const segs = [];
  let k = kEnd;
  x = n - 1;
  for (let d = D; d >= 1; d--) {
    const Vp = Vs[d - 1];
    const j = (k + d) >> 1;
    const xDel = j - 1 >= 0 ? Vp[j - 1] : NO_PATH;
    const xIns = j < Vp.length ? Vp[j] : NO_PATH;
    const canDel = xDel !== NO_PATH && xDel + 1 < n;
    const canIns = xIns !== NO_PATH && xIns - k < m;
    let del;
    let xPost;
    if (canDel && (!canIns || xDel + 1 >= xIns)) {
      del = true;
      xPost = xDel + 1;
    } else {
      del = false;
      xPost = xIns;
    }
    const snake = x - xPost;
    if (snake > 0) segs.push([KEEP, snake]);
    segs.push([del ? DEL : INS, 1]);
    if (del) {
      k = k - 1;
      x = xDel;
    } else {
      k = k + 1;
      x = xIns;
    }
  }
  if (x + 1 > 0) segs.push([KEEP, x + 1]);
  segs.reverse();
  const runs = [];
  for (let i = 0; i < segs.length; i++) {
    const kind = segs[i][0];
    const count = segs[i][1];
    const lastRun = runs.length > 0 ? runs[runs.length - 1] : undefined;
    if (lastRun !== undefined && lastRun.kind === kind) lastRun.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  // Identical texts are the first line alone: skip tokenizing and the search.
  if (input.old === input.new) {
    const n = input.old === '' ? 0 : input.old.split('\n').length - (input.old.endsWith('\n') ? 1 : 0);
    return `makefun-diff/1 old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }
  const map = new Map();
  const texts = [];
  const A = tokenize(input.old, map, texts);
  const B = tokenize(input.new, map, texts);
  const n = A.length;
  const m = B.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const mid = myersRuns(A, B, prefix, n - suffix, prefix, m - suffix);
  for (let i = 0; i < mid.length; i++) runs.push(mid[i]);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept
  // lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i++) {
    const r = runs[i];
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) {
        const line = texts[A[at]];
        if (line.endsWith('\n')) out.push('=' + line);
        else out.push('=' + line + '\n%\n');
      }
      for (let k = 0; k < c.dels; k++) {
        const line = texts[A[c.o + k]];
        if (line.endsWith('\n')) out.push('-' + line);
        else out.push('-' + line + '\n%\n');
      }
      for (let k = 0; k < c.ins; k++) {
        const line = texts[B[c.p + k]];
        if (line.endsWith('\n')) out.push('+' + line);
        else out.push('+' + line + '\n%\n');
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) {
      const line = texts[A[at]];
      if (line.endsWith('\n')) out.push('=' + line);
      else out.push('=' + line + '\n%\n');
    }
  }
  return out.join('');
}
