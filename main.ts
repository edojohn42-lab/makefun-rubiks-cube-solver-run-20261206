// Rubik's Cube solver for make.fun rubiks-cube-solver-01 (run 20261206).
// Two-phase Kociemba solver written from scratch: cubie model, runtime-generated
// move + pruning tables, IDA* search with iterative deepening over total length.
// All search budgets are deterministic node counts — the program never reads a
// clock and never uses randomness, so two executions write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie model
// Faces U,R,F,D,L,B = 0..5. Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB = 0..7.
// Edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR = 0..11. (The competition's cube
// definition; the checker replays solutions with the same model.)
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
// Facelet indices of each corner/edge position (Kociemba order, f = 9*face + n-1).
const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const FACE_CH = 'URFDLB';

// 18 moves: index = face*3 + pow, pow 0 = quarter CW, 1 = half, 2 = quarter CCW.
const MCP: Int8Array[] = [], MCO: Int8Array[] = [], MEP: Int8Array[] = [], MEO: Int8Array[] = [];
{
  const idc = [0, 1, 2, 3, 4, 5, 6, 7], ide = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const z8 = new Int8Array(8), z12 = new Int8Array(12);
  const compose = (cp: number[], co: number[], ep: number[], eo: number[],
                   bcp: number[], bco: number[], bep: number[], beo: number[]) => {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[bcp[i]]; nco[i] = (co[bcp[i]] + bco[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[bep[i]]; neo[i] = (eo[bep[i]] + beo[i]) % 2; }
    return [ncp, nco, nep, neo] as const;
  };
  for (let f = 0; f < 6; f++) {
    let cur = [idc, z8, ide, z12] as readonly [number[], Int8Array, number[], Int8Array];
    for (let p = 0; p < 3; p++) {
      cur = compose(cur[0] as number[], Array.from(cur[1]), cur[2] as number[], Array.from(cur[3]),
                    BASIC_CP[f], BASIC_CO[f], BASIC_EP[f], BASIC_EO[f]);
      MCP.push(Int8Array.from(cur[0])); MCO.push(Int8Array.from(cur[1]));
      MEP.push(Int8Array.from(cur[2])); MEO.push(Int8Array.from(cur[3]));
    }
  }
}

interface Cubie { cp: Int8Array; co: Int8Array; ep: Int8Array; eo: Int8Array }

function fromFacelets(s: string): Cubie {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 3 && s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    co[i] = o;
    const name = s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]];
    cp[i] = CCOL.indexOf(name);
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    for (let j = 0; j < 12; j++) {
      if (ECOL[j][0] === a && ECOL[j][1] === b) { ep[i] = j; eo[i] = 0; break; }
      if (ECOL[j][0] === b && ECOL[j][1] === a) { ep[i] = j; eo[i] = 1; break; }
    }
  }
  return { cp, co, ep, eo };
}

function applyMove(c: Cubie, m: number): Cubie {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  const bcp = MCP[m], bco = MCO[m], bep = MEP[m], beo = MEO[m];
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[bcp[i]]; co[i] = (c.co[bcp[i]] + bco[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[bep[i]]; eo[i] = (c.eo[bep[i]] + beo[i]) % 2; }
  return { cp, co, ep, eo };
}

// ------------------------------------------------------------- coordinates
const CNK: number[][] = [];
for (let n = 0; n <= 12; n++) { CNK.push([]); for (let k = 0; k <= 12; k++) CNK[n].push(k === 0 ? 1 : n === 0 ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k]); }
const cnk = (n: number, k: number) => (k < 0 || k > n || n < 0 ? 0 : CNK[n][k]);
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

function twistOf(co: Int8Array): number { let t = 0; for (let i = 0; i < 7; i++) t = 3 * t + co[i]; return t; }
function flipOf(eo: Int8Array): number { let f = 0; for (let i = 0; i < 11; i++) f = 2 * f + eo[i]; return f; }
function sliceOf(ep: Int8Array): number {
  let s = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { s += cnk(i, ++k); }
  return s;
}
function permOf(p: ArrayLike<number>, n: number): number {
  let v = 0;
  for (let i = 0; i < n - 1; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    v += c * FACT[n - 1 - i];
  }
  return v;
}
function permOf4(a: number, b: number, c: number, d: number): number {
  // Lehmer code of the permutation (a,b,c,d) of 0..3.
  const c0 = (b < a ? 1 : 0) + (c < a ? 1 : 0) + (d < a ? 1 : 0);
  const c1 = (c < b ? 1 : 0) + (d < b ? 1 : 0);
  const c2 = d < c ? 1 : 0;
  return c0 * 6 + c1 * 2 + c2;
}
function slicePermOf(ep: Int8Array): number {
  const v = [ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8];
  return permOf(v, 4);
}

// ------------------------------------------------- coordinate move tables
const SLICE_SOLVED = 494; // colex rank of positions {8,9,10,11}
let twistMove: Uint16Array, flipMove: Uint16Array, sliceMove: Uint16Array;
let cornMove: Uint16Array, edgeMove: Uint16Array, sPermMove: Uint16Array;
let pruneTS: Uint8Array, pruneFS: Uint8Array, pruneCS: Uint8Array, pruneES: Uint8Array;
let pruneTF: Uint8Array;
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U,U2,U',D,D2,D',R2,F2,L2,B2

function decodeTwist(t: number, co: Int8Array): void {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
function decodeFlip(f: number, eo: Int8Array): void {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f & 1; sum += eo[i]; f >>= 1; }
  eo[11] = sum & 1;
}
function decodeSlice(s: number, ep: Int8Array): void {
  // positions of the 4 slice edges, colex decode
  const pos = [0, 0, 0, 0];
  let hi = 11;
  for (let k = 4; k >= 1; k--) {
    let p = hi;
    while (cnk(p, k) > s) p--;
    pos[k - 1] = p; s -= cnk(p, k); hi = p - 1;
  }
  // non-slice positions receive edges 0..7 in order; slice positions 8..11 in order
  let ai = 0, bi = 0;
  for (let i = 0; i < 12; i++) { if (bi < 4 && pos[bi] === i) { ep[i] = 8 + bi; bi++; } else { ep[i] = ai++; } }
}
function decodePerm(v: number, n: number, out: Int8Array): void {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (v / f) | 0;
    v -= d * f;
    out[i] = avail[d];
    avail.splice(d, 1);
  }
}

function buildTables(): void {
  const co = new Int8Array(8), eo = new Int8Array(12), ep = new Int8Array(12), prm = new Int8Array(8);
  twistMove = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    decodeTwist(t, co);
    for (let m = 0; m < 18; m++) {
      const bcp = MCP[m], bco = MCO[m], nc = new Int8Array(8);
      for (let i = 0; i < 8; i++) nc[i] = (co[bcp[i]] + bco[i]) % 3;
      twistMove[t * 18 + m] = twistOf(nc);
    }
  }
  flipMove = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    decodeFlip(f, eo);
    for (let m = 0; m < 18; m++) {
      const bep = MEP[m], beo = MEO[m], ne = new Int8Array(12);
      for (let i = 0; i < 12; i++) ne[i] = (eo[bep[i]] + beo[i]) % 2;
      flipMove[f * 18 + m] = flipOf(ne);
    }
  }
  sliceMove = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    decodeSlice(s, ep);
    for (let m = 0; m < 18; m++) {
      const bep = MEP[m], ne = new Int8Array(12);
      for (let i = 0; i < 12; i++) ne[i] = ep[bep[i]];
      sliceMove[s * 18 + m] = sliceOf(ne);
    }
  }
  cornMove = new Uint16Array(40320 * 18);
  for (let v = 0; v < 40320; v++) {
    decodePerm(v, 8, prm);
    for (let m = 0; m < 18; m++) {
      const bcp = MCP[m], np = new Int8Array(8);
      for (let i = 0; i < 8; i++) np[i] = prm[bcp[i]];
      cornMove[v * 18 + m] = permOf(np, 8);
    }
  }
  edgeMove = new Uint16Array(40320 * 18);
  sPermMove = new Uint16Array(24 * 18);
  {
    // UD-edge permutation coordinate: defined on states whose ep[0..7] is a
    // permutation of 0..7 (always true inside phase 2). Table entries for
    // moves that would break that are never read.
    for (let v = 0; v < 40320; v++) {
      decodePerm(v, 8, prm);
      const full = new Int8Array(12);
      for (let i = 0; i < 8; i++) full[i] = prm[i];
      for (let i = 0; i < 4; i++) full[8 + i] = 8 + i;
      for (let m = 0; m < 18; m++) {
        const bep = MEP[m], ne = new Int8Array(12);
        for (let i = 0; i < 12; i++) ne[i] = full[bep[i]];
        let ok = true;
        for (let i = 0; i < 8; i++) if (ne[i] >= 8) { ok = false; break; }
        edgeMove[v * 18 + m] = ok ? permOf(ne.subarray(0, 8), 8) : 0;
      }
    }
    for (let v = 0; v < 24; v++) {
      const p4 = new Int8Array(4);
      decodePerm(v, 4, p4);
      const full = new Int8Array(12);
      for (let i = 0; i < 8; i++) full[i] = i;
      for (let i = 0; i < 4; i++) full[8 + i] = 8 + p4[i];
      for (let m = 0; m < 18; m++) {
        const bep = MEP[m], ne = new Int8Array(12);
        for (let i = 0; i < 12; i++) ne[i] = full[bep[i]];
        let ok = true;
        for (let i = 0; i < 4; i++) if (ne[8 + i] < 8) { ok = false; break; }
        if (ok) {
          const w = [ne[8] - 8, ne[9] - 8, ne[10] - 8, ne[11] - 8];
          sPermMove[v * 18 + m] = permOf(w, 4);
        }
      }
    }
  }
  // ---- pruning tables by BFS over coordinate pairs
  const bfs = (size: number, start: number, moves: number[],
               step: (idx: number, m: number) => number): Uint8Array => {
    const dist = new Uint8Array(size).fill(255);
    const q = new Int32Array(size);
    let qh = 0, qt = 0;
    dist[start] = 0; q[qt++] = start;
    while (qh < qt) {
      const cur = q[qh++];
      const d = dist[cur] + 1;
      for (const m of moves) {
        const nx = step(cur, m);
        if (dist[nx] === 255) { dist[nx] = d; q[qt++] = nx; }
      }
    }
    return dist;
  };
  const ALL = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
  pruneTS = bfs(2187 * 495, SLICE_SOLVED, ALL, (idx, m) => {
    const t = (idx / 495) | 0, s = idx % 495;
    return twistMove[t * 18 + m] * 495 + sliceMove[s * 18 + m];
  });
  pruneFS = bfs(2048 * 495, SLICE_SOLVED, ALL, (idx, m) => {
    const f = (idx / 495) | 0, s = idx % 495;
    return flipMove[f * 18 + m] * 495 + sliceMove[s * 18 + m];
  });
  // (twist x flip) table: a third phase-1 bound that ignores the slice; the
  // max of the three admissible bounds prunes phase-1 trees ~2.6x harder.
  {
    const N = 2187 * 2048;
    pruneTF = new Uint8Array(N).fill(255);
    const q = new Int32Array(N);
    let qh = 0, qt = 0;
    pruneTF[0] = 0; q[qt++] = 0;
    while (qh < qt) {
      const cur = q[qh++];
      const t = (cur / 2048) | 0, f = cur % 2048;
      const d = pruneTF[cur] + 1;
      for (let m = 0; m < 18; m++) {
        const nx = twistMove[t * 18 + m] * 2048 + flipMove[f * 18 + m];
        if (pruneTF[nx] === 255) { pruneTF[nx] = d; q[qt++] = nx; }
      }
    }
  }
  pruneCS = bfs(40320 * 24, 0, P2MOVES, (idx, m) => {
    const c = (idx / 24) | 0, s = idx % 24;
    return cornMove[c * 18 + m] * 24 + sPermMove[s * 18 + m];
  });
  pruneES = bfs(40320 * 24, 0, P2MOVES, (idx, m) => {
    const e = (idx / 24) | 0, s = idx % 24;
    return edgeMove[e * 18 + m] * 24 + sPermMove[s * 18 + m];
  });
  buildBall();
}

// ------------------------------------------------------------ distance ball
// Exact distances for every phase-2 (G1) state within BALL_DEPTH moves of
// solved, in an open-addressing hash table (Float64 keys + Uint8 dists).
// Used to finish phase-2 completions greedily and to prune the phase-2 DFS
// with exact distances near the goal.
let ballKeys: Float64Array = new Float64Array(0);
let ballDist: Uint8Array = new Uint8Array(0);
const BALL_DEPTH = 8;
const BALL_BITS = 24;
const BALL_SIZE = 1 << BALL_BITS;
const BALL_MASK = BALL_SIZE - 1;

function ballHash(key: number): number {
  const lo = key % 4294967296;
  const hi = (key - lo) / 4294967296;
  return (Math.imul(lo ^ Math.imul(hi, 0x9e3779b1), 2654435761) >>> 0) >>> (32 - BALL_BITS);
}

function buildBall(): void {
  ballKeys = new Float64Array(BALL_SIZE).fill(-1);
  ballDist = new Uint8Array(BALL_SIZE);
  const keyOf = (c: number, e: number, s: number) => (c * 40320 + e) * 24 + s;
  const insert = (key: number, d: number): boolean => {
    let slot = ballHash(key);
    while (ballKeys[slot] !== -1) {
      if (ballKeys[slot] === key) return false;
      slot = (slot + 1) & BALL_MASK;
    }
    ballKeys[slot] = key;
    ballDist[slot] = d;
    return true;
  };
  insert(0, 0);
  let frontier = new Float64Array([0]);
  for (let d = 1; d <= BALL_DEPTH; d++) {
    // Preallocated typed buffer: a plain JS array of millions of boxed
    // numbers was the peak-memory spike of the whole program.
    const buf = new Float64Array(frontier.length * P2MOVES.length);
    let w = 0;
    for (let i = 0; i < frontier.length; i++) {
      const k = frontier[i];
      const sp = k % 24;
      const ce = (k - sp) / 24;
      const udep = ce % 40320;
      const corn = (ce - udep) / 40320;
      for (let j = 0; j < P2MOVES.length; j++) {
        const m = P2MOVES[j];
        const nk = keyOf(cornMove[corn * 18 + m], edgeMove[udep * 18 + m], sPermMove[sp * 18 + m]);
        if (insert(nk, d)) buf[w++] = nk;
      }
    }
    frontier = buf.subarray(0, w);
  }
}

// Exact phase-2 distance if the state is inside the ball, else -1.
function ballDistOf(corn: number, udep: number, sp: number): number {
  const key = (corn * 40320 + udep) * 24 + sp;
  let slot = ballHash(key);
  while (ballKeys[slot] !== -1) {
    if (ballKeys[slot] === key) return ballDist[slot];
    slot = (slot + 1) & BALL_MASK;
  }
  return -1;
}

// ------------------------------------------------------------------ search
// Two-phase search with best-tracking and total-length deepening.
//
// Stage A: for phase-1 depth d1 ascending, enumerate EVERY phase-1 solution
// of that exact depth and complete each with an exact phase-2 IDA*, keeping
// the best total found. This yields a good first answer quickly.
// Stage B: iterative deepening on the TOTAL length T = best-1, best-2, ...:
// for each T, split T = n1 + cap2 and run an exact-depth phase-1 search with
// the phase-2 cap fixed, so any success strictly improves the answer. All
// limits are deterministic node quotas (per-cube + a global ledger shared
// across cubes); no clocks, no randomness — two runs are byte-identical.

let nodes = 0;
let nodeLimit = Infinity;
let aborted = false;

const faceOf = (m: number) => (m / 3) | 0;
// Move-sequence pruning: never turn the same face twice in a row, and turn
// an opposite face only in a fixed order (kills commutative duplicates).
function allowed(m: number, prevFace: number): boolean {
  if (prevFace < 0) return true;
  const f = faceOf(m);
  if (f === prevFace) return false;
  if ((f + 3) % 6 === prevFace && f < prevFace) return false;
  return true;
}

// Allowed-move lists per previous face (index prevFace+1), ascending order —
// exactly the moves allowed() accepts, without per-move checks in hot loops.
const MOVES_AFTER: Int8Array[] = [];
const P2_AFTER: Int8Array[] = [];
const FACE_OF = new Int8Array(18);
for (let m = 0; m < 18; m++) FACE_OF[m] = (m / 3) | 0;
for (let pf = -1; pf < 6; pf++) {
  const l1: number[] = [], l2: number[] = [];
  for (let m = 0; m < 18; m++) if (allowed(m, pf)) l1.push(m);
  for (const m of P2MOVES) if (allowed(m, pf)) l2.push(m);
  MOVES_AFTER.push(Int8Array.from(l1));
  P2_AFTER.push(Int8Array.from(l2));
}

let path1: number[] = [];
let path2: number[] = [];
let bestPath: number[] | null = null;
let bestLen = Infinity;

// Working coordinate state for phase 1 (mutated along the DFS path).
let wTwist = 0, wFlip = 0, wSlice = 0;
let rootTwist = 0, rootFlip = 0, rootSlice = 0;

function lb1(twist: number, flip: number, slice: number): number {
  const a = pruneTS[twist * 495 + slice];
  const b = pruneFS[flip * 495 + slice];
  const c = pruneTF[twist * 2048 + flip];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}

// Reconstruct the full cubie state after path1 and run phase 2 on it.
// On success, records the combined solution if it beats the incumbent.
// Scratch buffers for the endpoint replay (no per-call allocation: this
// runs hundreds of thousands of times per set).
const rpCpA = new Int8Array(8), rpCpB = new Int8Array(8);
const rpEpA = new Int8Array(12), rpEpB = new Int8Array(12);

function tryPhase2(cap: number, prevFace: number): boolean {
  if (cap < 0) return false;
  let cp = rpCpA, ep = rpEpA, ncp = rpCpB, nep = rpEpB;
  cp.set(rootCp); ep.set(rootEp);
  for (let i = 0; i < path1.length; i++) {
    const m = path1[i];
    const bcp = MCP[m], bep = MEP[m];
    for (let j = 0; j < 8; j++) ncp[j] = cp[bcp[j]];
    for (let j = 0; j < 12; j++) nep[j] = ep[bep[j]];
    const tcp = cp; cp = ncp; ncp = tcp;
    const tep = ep; ep = nep; nep = tep;
  }
  // Phase-2 coordinates (valid because path1 ends in G1).
  const corn = permOf(cp, 8);
  const udep = permOf(ep, 8);
  const sp = permOf4(ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8);
  // Inside the distance ball the phase-2 distance is exact: finish greedily
  // by descending the ball (each step picks a move that lowers the exact
  // distance by one), no search needed.
  const bd = ballDistOf(corn, udep, sp);
  if (bd >= 0) {
    if (bd > cap) return false;
    const seq: number[] = [];
    let cc = corn, ee = udep, ss = sp, rem = bd;
    while (rem > 0) {
      let stepped = false;
      for (let j = 0; j < P2MOVES.length; j++) {
        const m = P2MOVES[j];
        const nc = cornMove[cc * 18 + m], ne = edgeMove[ee * 18 + m], ns = sPermMove[ss * 18 + m];
        if (ballDistOf(nc, ne, ns) === rem - 1) {
          seq.push(m); cc = nc; ee = ne; ss = ns; rem--; stepped = true; break;
        }
      }
      if (!stepped) break; // cannot happen with exact distances; fall through to IDA*
    }
    if (rem === 0) {
      path2 = seq;
      const total = path1.length + path2.length;
      if (total < bestLen) {
        bestLen = total;
        bestPath = path1.concat(path2);
      }
      return true;
    }
  }
  const lb = Math.max(pruneCS[corn * 24 + sp], pruneES[udep * 24 + sp]);
  if (lb > cap) return false;
  p2RootFace = path1.length ? faceOf(path1[path1.length - 1]) : -1;
  p2Aborted = false;
  p2Limit = nodes + p2BudgetPerCall;
  path2 = [];
  if (dfs2(corn, udep, sp, 0, cap, prevFace)) {
    const total = path1.length + path2.length;
    if (total < bestLen) {
      bestLen = total;
      bestPath = path1.concat(path2);
    }
    return true;
  }
  return false;
}

function dfs2(corn: number, udep: number, sp: number, depth: number, limit: number, prevFace: number): boolean {
  // Single-pass depth-bounded DFS: succeeds with any completion of length
  // <= limit (the goal is tested at entry, not only at exact depth), so a
  // phase-2 completion costs one tree instead of an IDA* ladder of trees.
  if (corn === 0 && udep === 0 && sp === 0) return true;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  if (nodes > p2Limit) { p2Aborted = true; return false; }
  const rem = limit - depth;
  if (pruneCS[corn * 24 + sp] > rem || pruneES[udep * 24 + sp] > rem) return false;
  if (rem <= BALL_DEPTH) {
    const bd = ballDistOf(corn, udep, sp);
    if (bd > rem) return false;
    if (bd >= 0) {
      // Inside the ball: finish greedily by descending exact distances.
      let cc = corn, ee = udep, ss = sp, r = bd;
      const mark = path2.length;
      while (r > 0) {
        let stepped = false;
        for (let j = 0; j < P2MOVES.length; j++) {
          const m = P2MOVES[j];
          const nc = cornMove[cc * 18 + m], ne = edgeMove[ee * 18 + m], ns = sPermMove[ss * 18 + m];
          if (ballDistOf(nc, ne, ns) === r - 1) {
            path2.push(m); cc = nc; ee = ne; ss = ns; r--; stepped = true; break;
          }
        }
        if (!stepped) { path2.length = mark; return false; }
      }
      return true;
    }
  }
  const moves2 = depth === 0 ? P2MOVES : P2_AFTER[prevFace + 1];
  for (let i = 0; i < moves2.length; i++) {
    const m = moves2[i];
    if (depth === 0 && p2RootFace >= 0 && FACE_OF[m] === p2RootFace) continue;
    path2.push(m);
    if (dfs2(cornMove[corn * 18 + m], edgeMove[udep * 18 + m], sPermMove[sp * 18 + m], depth + 1, limit, FACE_OF[m])) return true;
    path2.pop();
    if (aborted || p2Aborted) return false;
  }
  return false;
}

// Exact-depth phase-1 DFS that stops at the first completed solution whose
// phase-2 part fits cap2 (used by stage B splits and as a stage A fallback).
function dfs1First(depth: number, d1: number, cap2: number, prevFace: number): boolean {
  if (++nodes > nodeLimit) { aborted = true; return false; }
  if (depth === d1) {
    if (wTwist === 0 && wFlip === 0 && wSlice === SLICE_SOLVED) return tryPhase2(cap2, prevFace);
    return false;
  }
  if (depth + lb1(wTwist, wFlip, wSlice) > d1) return false;
  const st = wTwist, sf = wFlip, ss = wSlice;
  const moves = MOVES_AFTER[prevFace + 1];
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i];
    wTwist = twistMove[st * 18 + m];
    wFlip = flipMove[sf * 18 + m];
    wSlice = sliceMove[ss * 18 + m];
    path1.push(m);
    if (dfs1First(depth + 1, d1, cap2, FACE_OF[m])) return true;
    path1.pop();
    if (aborted) return false;
  }
  wTwist = st; wFlip = sf; wSlice = ss;
  return false;
}

// Exact-depth phase-1 DFS that enumerates ALL G1 endpoints of depth d1 and
// completes each, keeping the best total (stage A). The phase-2 cap shrinks
// dynamically as the incumbent improves.
function dfs1Enum(depth: number, d1: number, prevFace: number): void {
  if (++nodes > nodeLimit) { aborted = true; return; }
  if (depth === d1) {
    if (wTwist === 0 && wFlip === 0 && wSlice === SLICE_SOLVED) {
      tryPhase2(Math.min(bestLen, 23) - 1 - d1, prevFace);
    }
    return;
  }
  if (depth + lb1(wTwist, wFlip, wSlice) > d1) return;
  const st = wTwist, sf = wFlip, ss = wSlice;
  const moves = MOVES_AFTER[prevFace + 1];
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i];
    wTwist = twistMove[st * 18 + m];
    wFlip = flipMove[sf * 18 + m];
    wSlice = sliceMove[ss * 18 + m];
    path1.push(m);
    dfs1Enum(depth + 1, d1, FACE_OF[m]);
    path1.pop();
    if (aborted) { wTwist = st; wFlip = sf; wSlice = ss; return; }
  }
  wTwist = st; wFlip = sf; wSlice = ss;
}

let p2RootFace = -1;
let p2BudgetPerCall = Infinity; // per-tryPhase2 node allowance (stage A caps it)
let p2Limit = Infinity;
let p2Aborted = false; // face of phase-1's last move; phase-2's first move may
// use any other face (opposite-face ordering must not apply at the boundary)
let rootCp: Int8Array = new Int8Array(8);
let rootEp: Int8Array = new Int8Array(12);

// Node quotas. Stage A is cheap and guarantees an answer; stage B deepening
// gets the bulk, bounded per cube and by the caller's global ledger share.
// ------------------------------------------------------------- multi-axis
// The two-phase machinery privileges the U/D axis. Running it on three
// orientations of the same cube (identity, R->U rotation, F->U rotation) and
// keeping the best is the classic min2phase lever: different axes admit
// different short two-phase decompositions. Rotations act on the facelet
// string (perms generated from 3D facelet coordinates and verified); a
// solution found in a rotated frame maps back move-by-move through the
// rotation's face map (proper rotations preserve turn direction).
const AXES: { perm: number[] | null; faceMap: number[] }[] = [
  { perm: null, faceMap: [0, 1, 2, 3, 4, 5] },
  {
    perm: [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47],
    faceMap: [1, 3, 2, 4, 0, 5],
  },
  {
    perm: [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    faceMap: [2, 1, 3, 5, 4, 0],
  },
];
const AXIS_POOLS = [6_500_000, 3_000_000, 3_000_000];

function setRoot(c: Cubie): void {
  rootCp = c.cp; rootEp = c.ep;
  rootTwist = wTwist = twistOf(c.co);
  rootFlip = wFlip = flipOf(c.eo);
  rootSlice = wSlice = sliceOf(c.ep);
}

// Stage A in one frame: enumerate phase-1 endpoints depth by depth,
// completing each with the ball / phase-2 IDA*. Only solutions shorter than
// capLen are recorded. Returns the frame-local best path (or null).
function stageA(c: Cubie, pool: number, capLen: number, maxD1 = 12): number[] | null {
  setRoot(c);
  bestPath = null;
  bestLen = capLen;
  const h1 = lb1(wTwist, wFlip, wSlice);
  nodeLimit = nodes + pool;
  p2BudgetPerCall = 20_000;
  aborted = false;
  for (let d1 = h1; d1 <= maxD1 && d1 < bestLen; d1++) {
    path1 = [];
    wTwist = rootTwist; wFlip = rootFlip; wSlice = rootSlice;
    dfs1Enum(0, d1, -1);
    if (aborted) break;
    aborted = false;
  }
  if (bestPath === null && capLen === Infinity) {
    // Widened fallback (only needed when no axis has produced anything).
    p2BudgetPerCall = Infinity;
    nodeLimit = nodes + 30_000_000;
    aborted = false;
    for (let d1 = h1; d1 <= 18 && bestPath === null; d1++) {
      path1 = [];
      wTwist = rootTwist; wFlip = rootFlip; wSlice = rootSlice;
      if (dfs1First(0, d1, 32 - d1, -1)) break;
      if (aborted) break;
    }
  }
  return bestPath;
}

// Stage C in one frame: deepen by enumerating phase-1 depths 13-14, which
// stage A never reaches. Only ball-finished or tightly-capped completions
// can improve the incumbent, so a partial (quota-bounded) prefix of these
// huge trees is still productive.
function stageC(c: Cubie, incumbent: number[], quota: number): number[] {
  p2BudgetPerCall = Infinity;
  setRoot(c);
  bestPath = incumbent;
  bestLen = incumbent.length;
  const h1 = lb1(wTwist, wFlip, wSlice);
  nodeLimit = nodes + quota;
  aborted = false;
  for (let d1 = Math.max(13, h1); d1 <= 14 && d1 < bestLen; d1++) {
    path1 = [];
    wTwist = rootTwist; wFlip = rootFlip; wSlice = rootSlice;
    dfs1Enum(0, d1, -1);
    if (aborted) break;
    aborted = false;
  }
  return bestPath;
}

// Inverse of a cubie state: solving the inverse cube and inverting the
// move sequence back gives a solution of the original with the same length,
// but its two-phase decompositions differ — extra search diversity.
function inverseCubie(c: Cubie): Cubie {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function invertSeq(p: number[]): number[] {
  const out = new Array(p.length);
  for (let i = 0; i < p.length; i++) {
    const m = p[p.length - 1 - i];
    out[i] = ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3));
  }
  return out;
}

function solveCube(facelets: string, stageBQuota: number): number[] | null {
  // Frames: the three rotations, then the inverses of the same rotations.
  // Each frame maps its local solution path back to original-cube moves.
  const frames: { c: Cubie; pool: number; map: (p: number[]) => number[] }[] = [];
  for (let a = 0; a < AXES.length; a++) {
    const ax = AXES[a];
    const s = ax.perm ? ax.perm.map((srcIdx) => facelets[srcIdx]).join('') : facelets;
    const c = fromFacelets(s);
    const fm = ax.faceMap;
    frames.push({ c, pool: AXIS_POOLS[a], map: (p) => p.map((m) => fm[faceOf(m)] * 3 + (m % 3)) });
  }
  for (let a = 0; a < AXES.length; a++) {
    const ax = AXES[a];
    const fm = ax.faceMap;
    const ci = inverseCubie(frames[a].c);
    frames.push({ c: ci, pool: 3_000_000, map: (p) => invertSeq(p).map((m) => fm[faceOf(m)] * 3 + (m % 3)) });
  }
  let bestOverall: number[] | null = null;
  let bestC: Cubie | null = null;
  let bestFramePath: number[] | null = null;
  let bestMap: ((p: number[]) => number[]) | null = null;
  for (let a = 0; a < frames.length; a++) {
    const fr = frames[a];
    // Adaptive allocation: once a frame has produced a good incumbent, the
    // remaining frames only get a shallow pass (their deep trees rarely beat
    // a good incumbent); the saved budget flows to stage C on the best frame.
    const deep = a === 0 || !bestOverall || bestOverall.length > 20;
    const p = stageA(fr.c, deep ? fr.pool : 1_200_000, bestOverall ? bestOverall.length : Infinity, deep ? 12 : 11);
    if (p && (!bestOverall || p.length < bestOverall.length)) {
      bestOverall = fr.map(p);
      bestC = fr.c;
      bestFramePath = p;
      bestMap = fr.map;
    }
  }
  if (bestC && bestFramePath && bestMap) {
    const p2 = stageC(bestC, bestFramePath, stageBQuota);
    if (p2.length < bestFramePath.length) {
      bestOverall = bestMap(p2);
    }
  }
  return bestOverall;
}

// -------------------------------------------------------------------- main
const moveName = (m: number) => FACE_CH[faceOf(m)] + (m % 3 === 0 ? '' : m % 3 === 1 ? '2' : "'");
buildTables();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
// Global stage-B ledger: shared across cubes, split fairly by what's left.
let ledgerB = 100_000_000;
for (let ci = 0; ci < ids.length; ci++) {
  const id = ids[ci];
  const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const quotaB = Math.max(1_000_000, Math.min(10_000_000, Math.floor(ledgerB / (ids.length - ci))));
  const before = nodes;
  const sol = solveCube(s, quotaB);
  ledgerB -= Math.max(0, nodes - before - 0); // stage A + B both draw down the ledger view
  if (ledgerB < 0) ledgerB = 0;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol && sol.length ? sol.map(moveName).join(' ') + '\n' : '\n');
}
