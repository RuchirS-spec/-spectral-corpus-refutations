// Nested Rollout Policy Adaptation (NRPA) for refuting graph conjectures.
// A playout grows a connected graph from K1: each move either attaches a new vertex
// to vertex i, or adds an edge i-j. Every intermediate graph with n >= NMIN is scored;
// a playout's score is the best prefix, so the counterexample size is found by the search.
// Usage: ./mcs CONJ NMAX SECONDS SEED
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
extern "C" void dsyev_(char*, char*, int*, double*, int*, double*, double*, int*, int*);

static string CONJ; static int NMAX, NMIN = 3; static mt19937_64 rng;
static const double NEG = -1e18, TOL = 1e-7;
static long evals = 0;

struct G { int n = 1, m = 0; u64 adj[64] = {0}; };

// ---------- invariants ----------
static void eig(const G& g, vector<double>& w) {
  int n = g.n, lw = 8 * n, info; vector<double> a(n * n, 0), work(lw); w.assign(n, 0);
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (g.adj[i] >> j & 1) a[i * n + j] = 1;
  char N = 'N', U = 'U'; dsyev_(&N, &U, &n, a.data(), &n, w.data(), work.data(), &lw, &info);
}  // ascending
static void ecc(const G& g, vector<int>& e, vector<int>& tot) {
  int n = g.n; e.assign(n, 0); tot.assign(n, 0);
  for (int s = 0; s < n; s++) {
    u64 seen = 1ULL << s, fr = seen; int d = 0;
    while (fr) { u64 nx = 0; for (u64 f = fr; f; f &= f - 1) nx |= g.adj[__builtin_ctzll(f)];
      nx &= ~seen; if (!nx) break; d++; tot[s] += d * __builtin_popcountll(nx); seen |= nx; fr = nx; }
    e[s] = d;
  }
}
static int mis_best;
static void mis_rec(const G& g, u64 cand, int size) {
  if (!cand) { mis_best = max(mis_best, size); return; }
  if (size + __builtin_popcountll(cand) <= mis_best) return;
  int vmin = -1, dmin = 99, vmax = -1, dmax = -1;
  for (u64 c = cand; c; c &= c - 1) { int v = __builtin_ctzll(c), d = __builtin_popcountll(g.adj[v] & cand);
    if (d < dmin) dmin = d, vmin = v; if (d > dmax) dmax = d, vmax = v; }
  if (dmin <= 1) { mis_rec(g, cand & ~g.adj[vmin] & ~(1ULL << vmin), size + 1); return; }
  mis_rec(g, cand & ~g.adj[vmax] & ~(1ULL << vmax), size + 1);
  mis_rec(g, cand & ~(1ULL << vmax), size);
}
static int independence(const G& g) { mis_best = 0; mis_rec(g, g.n == 64 ? ~0ULL : (1ULL << g.n) - 1, 0); return mis_best; }
static int matching(const G& g) {  // Edmonds blossom
  int n = g.n; vector<int> mt(n, -1), p(n), base(n); vector<char> used(n), bl(n);
  auto lca = [&](int a, int b) { vector<char> u(n, 0);
    for (;;) { a = base[a]; u[a] = 1; if (mt[a] == -1) break; a = p[mt[a]]; }
    for (;;) { b = base[b]; if (u[b]) return b; b = p[mt[b]]; } };
  auto mark = [&](int v, int b, int ch) { while (base[v] != b) { bl[base[v]] = bl[base[mt[v]]] = 1; p[v] = ch; ch = mt[v]; v = p[mt[v]]; } };
  auto find = [&](int root) {
    fill(used.begin(), used.end(), 0); fill(p.begin(), p.end(), -1); for (int i = 0; i < n; i++) base[i] = i;
    used[root] = 1; deque<int> q{root};
    while (!q.empty()) { int v = q.front(); q.pop_front();
      for (u64 a = g.adj[v]; a; a &= a - 1) { int to = __builtin_ctzll(a);
        if (base[v] == base[to] || mt[v] == to) continue;
        if (to == root || (mt[to] != -1 && p[mt[to]] != -1)) { int cb = lca(v, to); fill(bl.begin(), bl.end(), 0);
          mark(v, cb, to); mark(to, cb, v);
          for (int i = 0; i < n; i++) if (bl[base[i]]) { base[i] = cb; if (!used[i]) { used[i] = 1; q.push_back(i); } } }
        else if (p[to] == -1) { p[to] = v; if (mt[to] == -1) return to; used[mt[to]] = 1; q.push_back(mt[to]); } } }
    return -1; };
  int r = 0;
  for (int i = 0; i < n; i++) if (mt[i] == -1) { int v = find(i); if (v != -1) r++;
    while (v != -1) { int pv = p[v], ppv = mt[pv]; mt[v] = pv; mt[pv] = v; v = ppv; } }
  return r;
}
static bool bipartite(const G& g) {
  vector<int> c(g.n, -1); c[0] = 0; deque<int> q{0};
  while (!q.empty()) { int v = q.front(); q.pop_front();
    for (u64 a = g.adj[v]; a; a &= a - 1) { int t = __builtin_ctzll(a);
      if (c[t] < 0) { c[t] = 1 - c[v]; q.push_back(t); } else if (c[t] == c[v]) return false; } }
  return true;
}
static double randic(const G& g) { double R = 0;
  for (int i = 0; i < g.n; i++) for (u64 a = g.adj[i] >> (i + 1); a; a &= a - 1) { int j = i + 1 + __builtin_ctzll(a);
    R += 1 / sqrt((double)__builtin_popcountll(g.adj[i]) * __builtin_popcountll(g.adj[j])); }
  return R; }

// ---------- conjectures: violation > 0  <=> counterexample; NEG if excluded by a rule ----------
static int clique(const G& g) { G c; c.n = g.n; u64 all = g.n == 64 ? ~0ULL : (1ULL << g.n) - 1;
  for (int i = 0; i < g.n; i++) c.adj[i] = ~g.adj[i] & all & ~(1ULL << i); return independence(c); }
static bool complete_multipartite(const G& g) {   // non-adjacency is an equivalence relation
  u64 all = (1ULL << g.n) - 1;
  for (int v = 0; v < g.n; v++) { u64 cls = ~g.adj[v] & all;
    for (u64 c = cls; c; c &= c - 1) { int u = __builtin_ctzll(c); if ((~g.adj[u] & all) != cls) return false; } }
  return true; }
static double violation_raw(const G& g);
static double violation(const G& g) {
  double v = violation_raw(g);
  return fabs(v) < 1e-9 ? NEG : v;          // rule: exact-equality cases (stars, K_n, ...) are trivial, skip them
}
static double violation_raw(const G& g) {
  int n = g.n; if (n < NMIN) return NEG; evals++;
  { u64 seen = 1, fr = 1; while (fr) { u64 nx = 0; for (u64 f = fr; f; f &= f - 1) nx |= g.adj[__builtin_ctzll(f)]; fr = nx & ~seen; seen |= nx; }
    if (__builtin_popcountll(seen) != n) return NEG; }   // rule: connected graphs only
  vector<double> w; vector<int> e, tot;
  if (CONJ == "l1_mu") { eig(g, w); return sqrt(n - 1.0) + 1 - (w[n - 1] + matching(g)); }
  if (CONJ == "l2_hc") { eig(g, w); double H = 0;
    for (int i = 0; i < n; i++) for (u64 a = g.adj[i] >> (i + 1); a; a &= a - 1) { int j = i + 1 + __builtin_ctzll(a);
      H += 2.0 / (__builtin_popcountll(g.adj[i]) + __builtin_popcountll(g.adj[j])); }
    return w[n - 2] - H; }
  if (CONJ == "l1_prox") { eig(g, w); ecc(g, e, tot); return w[n - 1] * (*min_element(tot.begin(), tot.end())) / (n - 1.0) - (n - 1); }
  if (CONJ == "l1_alpha") { eig(g, w); return sqrt(n - 1.0) - n + 1 - (w[n - 1] - independence(g)); }
  if (CONJ == "R_alpha") return randic(g) + independence(g) - (n - 1 + sqrt(n - 1.0));
  // ---- open ----
  if (CONJ == "643") { if (bipartite(g)) return NEG; eig(g, w); return w[n - 2] + 1 - randic(g); }
  if (CONJ == "643s") { eig(g, w); return w[n - 1] * w[n - 1] + (w[n - 2] + 1) * (w[n - 2] + 1) - 2.0 * g.m; }
  if (CONJ == "rad") { ecc(g, e, tot); return *min_element(e.begin(), e.end()) - 1 - randic(g); }
  if (CONJ == "rad_ch") { int d1 = 0, dmax = 0; for (int i = 0; i < n; i++) { int d = __builtin_popcountll(g.adj[i]); d1 += d == 1; dmax = max(dmax, d); }
    if (n % 2 == 0 && dmax == 2 && d1 == 2) return NEG;   // even paths are the stated exception
    ecc(g, e, tot); return *min_element(e.begin(), e.end()) - randic(g); }
  if (CONJ == "bn") {   // Bollobas-Nikiforov: lambda1^2 + lambda2^2 <= 2m(1 - 1/omega); open for omega >= 3
    int w0 = clique(g); if (w0 < 3 || w0 == n || complete_multipartite(g)) return NEG;   // proved cases
    eig(g, w); return w[n - 1] * w[n - 1] + w[n - 2] * w[n - 2] - 2.0 * g.m * (1 - 1.0 / w0); }
  if (CONJ == "R_avgd") { ecc(g, e, tot); double s = 0; for (int t : tot) s += t;   // Fajtlowicz: R >= average distance
    return s / (n * (n - 1.0)) - randic(g); }
  fprintf(stderr, "unknown conjecture\n"); exit(1);
}

// ---------- NRPA ----------
// action codes: attach new vertex to i -> i ; true twin of i -> NMAX+i ; false twin of i -> 2NMAX+i ;
//               add edge i<j -> 3NMAX + i*NMAX + j
static int MAXSTEPS; static const double ALPHA = 1.0; static double EDGE_PRIOR = 0.3, TWIN_PRIOR = 0.1;
struct Pol { vector<double> w; Pol() : w(3 * NMAX + NMAX * NMAX, 0) {} };
static void legal(const G& g, vector<int>& acts, vector<double>& bias) {
  acts.clear(); bias.clear(); int nA = g.n < NMAX ? g.n : 0, nE = 0;
  for (int i = 0; i < g.n; i++) for (int j = i + 1; j < g.n; j++) if (!(g.adj[i] >> j & 1)) nE++;
  double pA = 1 - EDGE_PRIOR - TWIN_PRIOR, pE = nA ? EDGE_PRIOR : 1.0;
  double bA = nA ? log(pA / nA) : 0, bT = nA ? log(TWIN_PRIOR / (2 * nA)) : 0, bE = nE ? log(pE / nE) : 0;
  for (int i = 0; i < nA; i++) { acts.push_back(i); bias.push_back(bA);
    if (TWIN_PRIOR > 0) { acts.push_back(NMAX + i); bias.push_back(bT); if (g.adj[i]) { acts.push_back(2 * NMAX + i); bias.push_back(bT); } } }
  for (int i = 0; i < g.n; i++) for (int j = i + 1; j < g.n; j++) if (!(g.adj[i] >> j & 1)) { acts.push_back(3 * NMAX + i * NMAX + j); bias.push_back(bE); }
}
static void apply(G& g, int c) {
  if (c < NMAX) { int v = g.n++; g.adj[v] |= 1ULL << c; g.adj[c] |= 1ULL << v; g.m++; }
  else if (c < 3 * NMAX) { int i = c % NMAX, v = g.n++; u64 nb = g.adj[i] | (c < 2 * NMAX ? 1ULL << i : 0);
    g.adj[v] = nb; for (u64 a = nb; a; a &= a - 1) g.adj[__builtin_ctzll(a)] |= 1ULL << v; g.m += __builtin_popcountll(nb); }
  else { c -= 3 * NMAX; int i = c / NMAX, j = c % NMAX; g.adj[i] |= 1ULL << j; g.adj[j] |= 1ULL << i; g.m++; }
}
static pair<double, vector<int>> playout(const Pol& P) {
  G g; vector<int> seq, acts; vector<double> bias, pr; double best = NEG; int bestlen = 0;
  for (int s = 0; s < MAXSTEPS; s++) {
    legal(g, acts, bias); if (acts.empty()) break;
    pr.resize(acts.size()); double mx = -1e300;
    for (size_t k = 0; k < acts.size(); k++) { pr[k] = P.w[acts[k]] + bias[k]; mx = max(mx, pr[k]); }
    double z = 0; for (auto& x : pr) { x = exp(x - mx); z += x; }
    double r = uniform_real_distribution<double>(0, z)(rng); size_t k = 0;
    for (; k + 1 < acts.size(); k++) { r -= pr[k]; if (r <= 0) break; }
    apply(g, acts[k]); seq.push_back(acts[k]);
    double v = violation(g); if (v >= best && v > NEG) { best = v; bestlen = seq.size(); }
  }
  seq.resize(bestlen); return {best, seq};
}
static void adapt(Pol& P, const vector<int>& seq) {
  Pol Q = P; G g; vector<int> acts; vector<double> bias, pr;
  for (int c : seq) {
    legal(g, acts, bias); pr.resize(acts.size()); double mx = -1e300, z = 0;
    for (size_t k = 0; k < acts.size(); k++) { pr[k] = P.w[acts[k]] + bias[k]; mx = max(mx, pr[k]); }
    for (auto& x : pr) { x = exp(x - mx); z += x; }
    Q.w[c] += ALPHA; for (size_t k = 0; k < acts.size(); k++) Q.w[acts[k]] -= ALPHA * pr[k] / z;
    apply(g, c);
  }
  P = Q;
}
static double gbest = NEG; static vector<int> gseq; static chrono::steady_clock::time_point T0; static double SECS;
static bool timeup() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count() > SECS || gbest > TOL; }
static pair<double, vector<int>> nrpa(int level, Pol P, int iters) {
  if (level == 0) { auto r = playout(P); if (r.first > gbest) { gbest = r.first; gseq = r.second;
      fprintf(stderr, "t=%.0fs best_violation=%+.8f n=%d\n", chrono::duration<double>(chrono::steady_clock::now() - T0).count(), gbest,
        -1); } return r; }
  pair<double, vector<int>> best{NEG, {}};
  for (int i = 0; i < iters && !timeup(); i++) {
    auto r = nrpa(level - 1, P, iters);
    if (r.first >= best.first) best = r;
    adapt(P, best.second);
  }
  return best;
}
int main(int argc, char** argv) {
  CONJ = argv[1]; NMAX = atoi(argv[2]); SECS = atof(argv[3]); rng.seed(atoi(argv[4])); if (argc > 5) EDGE_PRIOR = atof(argv[5]); if (argc > 6) TWIN_PRIOR = atof(argv[6]);
  if (CONJ == "643" || CONJ == "643s" || CONJ == "rad" || CONJ == "rad_ch") NMIN = 11;
  if (CONJ == "bn") NMIN = 4;  // rule: n <= 10 already verified
  MAXSTEPS = 3 * NMAX; T0 = chrono::steady_clock::now(); int restarts = 0;
  while (!timeup()) { restarts++; nrpa(2, Pol(), 100); }
  G g; for (int c : gseq) apply(g, c);
  printf("{\"conj\":\"%s\",\"nmax\":%d,\"found\":%s,\"best_violation\":%.10f,\"n\":%d,\"m\":%d,\"evals\":%ld,\"restarts\":%d,\"secs\":%.1f,\"edges\":[",
         CONJ.c_str(), NMAX, gbest > TOL ? "true" : "false", gbest, g.n, g.m, evals, restarts,
         chrono::duration<double>(chrono::steady_clock::now() - T0).count());
  bool first = true;
  for (int i = 0; i < g.n; i++) for (int j = i + 1; j < g.n; j++) if (g.adj[i] >> j & 1) { printf("%s[%d,%d]", first ? "" : ",", i, j); first = false; }
  printf("]}\n");
}
