// Capitols 11x11 solver. Single-threaded.
// Build: g++ -O2 -std=c++20 -o capitols capitols.cpp
// Usage: ./capitols [maxsols [maxpiece [ex|bounds]]] < layout
//   layout: 11 lines of 11 chars (ex = the 5x5 example; bounds = print root bounds)
//   UPPERCASE / digits : fixed, complete states (same char = same state)
//   lowercase          : seed; same letter must end up in one state, which may grow into '.'
//   '.'                : free
// Optional lines "giant LETTER SIZE OP K [K2]" declare a big state of known size and symmetry
// (OP in doubled coords as in capitols.py: R Qr Qc | V k | H k | D k | A k); its seed cells use
// LETTER. Every free cell is then in a giant or in a small (<= maxpiece) state.
// Small states are enumerated directly as symmetric sets (Redelmeier on symmetry orbits) around
// the most enclosed free cell; bounds on distances and sizes are propagated to prune.
#include <bits/stdc++.h>
using namespace std;

const int MAXN = 121, INF = 1 << 29;
int n = 11, N = 121;
map<pair<int, int>, int> CL = {
    {{0, 1}, 8}, {{0, 2}, 4}, {{0, 5}, 11}, {{0, 9}, 5}, {{1, 7}, 11},
    {{2, 2}, 7}, {{2, 5}, 1}, {{2, 10}, 14},
    {{3, 0}, 28}, {{3, 3}, 51}, {{3, 6}, 1}, {{3, 8}, 6},
    {{4, 1}, 22}, {{4, 8}, 4}, {{4, 10}, 1},
    {{5, 3}, 15}, {{5, 5}, 10}, {{5, 7}, 0},
    {{6, 0}, 11}, {{6, 2}, 11}, {{6, 8}, 9},
    {{7, 2}, 17}, {{7, 4}, 14}, {{7, 7}, 10}, {{7, 10}, 13},
    {{8, 0}, 30}, {{8, 5}, 6}, {{8, 8}, 45}, {{9, 3}, 10},
    {{10, 1}, 26}, {{10, 5}, 0}, {{10, 8}, 77}, {{10, 9}, 61}};
map<pair<int, int>, int> EX = {{{0, 0}, 12}, {{0, 4}, 17}, {{1, 0}, 8}, {{1, 2}, 6}, {{1, 3}, 3},
    {{3, 1}, 7}, {{3, 2}, 6}, {{3, 4}, 10}, {{4, 0}, 25}, {{4, 4}, 0}};

int clue[MAXN];              // -1 = none
vector<int> nb[MAXN];
int owner[MAXN];             // state id, -1 = unfilled
char seed[MAXN];             // lowercase seed letter or 0
vector<int> stsize, scap;    // per state: size, capitol cell (-1 none)
int free_cnt = 0;
long long nodes = 0, sols = 0, maxsols = 2;
int maxpiece = N;
int seed_total[128];
vector<pair<int, vector<int>>> OPS;  // (symmetry type, cell map) for every lattice op

struct Giant {
    char letter;
    int size, id, count = 0;
    vector<int> map;          // the giant's symmetry, -1 = off grid
    bool can[MAXN];           // free cell still reachable by this giant
};
vector<Giant> giants;
int giant_of[128];            // seed letter -> giant index, -1 if none
bool is_giant_seed(int x) { return seed[x] && giant_of[(int)seed[x]] >= 0; }
int giant_idx(int x) {        // giant index owning cell x, or -1
    for (int j = 0; j < (int)giants.size(); j++) if (owner[x] == giants[j].id) return j;
    return -1;
}

vector<int> lattice_map(int k, int a, int b) {
    vector<int> M(N);
    for (int x = 0; x < N; x++) {
        int r = x / n, c = x % n, rr, cc;
        if (k == 0) rr = a - r, cc = b - c;
        else if (k == 1) rr = r, cc = a - c;
        else if (k == 2) rr = a - r, cc = c;
        else if (k == 3) rr = c + a, cc = r - a;
        else rr = a - c, cc = a - r;
        M[x] = rr >= 0 && rr < n && cc >= 0 && cc < n ? rr * n + cc : -1;
    }
    return M;
}

// symmetry: returns -2 if not symmetric, -1 if symmetric without capitol, else capitol cell
int sym(const vector<int>& S, int* ftype = nullptr) {
    static int mark[MAXN], stamp = 0;
    ++stamp;
    int r0 = n, r1 = -1, c0 = n, c1 = -1;
    for (int x : S) {
        mark[x] = stamp;
        int r = x / n, c = x % n;
        r0 = min(r0, r), r1 = max(r1, r), c0 = min(c0, c), c1 = max(c1, c);
    }
    bool any = false, allone = true;
    int fx = -1;
    for (int k = 0; k < 5; k++) {
        if (k >= 3 && r1 - r0 != c1 - c0) continue;
        bool ok = true;
        int cnt = 0, f = -1;
        for (int x : S) {
            int r = x / n, c = x % n, rr, cc;
            if (k == 0) rr = r0 + r1 - r, cc = c0 + c1 - c;
            else if (k == 1) rr = r, cc = c0 + c1 - c;
            else if (k == 2) rr = r0 + r1 - r, cc = c;
            else if (k == 3) rr = c - c0 + r0, cc = r - r0 + c0;
            else rr = r0 + c1 - c, cc = c0 + r1 - r;
            int y = rr * n + cc;
            if (mark[y] != stamp) { ok = false; break; }
            if (y == x) cnt++, f = x;
        }
        if (!ok) continue;
        if (!any && ftype) *ftype = k;
        any = true;
        if (cnt != 1 || (fx != -1 && fx != f)) allone = false;
        fx = f;
    }
    if (!any) return -2;
    return allone ? fx : -1;
}

bool connected(const vector<int>& P) {
    static int in[MAXN], stamp = 0;
    ++stamp;
    for (int x : P) in[x] = stamp;
    vector<int> st = {P[0]};
    in[P[0]] = -stamp;
    size_t cnt = 0;
    while (!st.empty()) {
        int x = st.back(); st.pop_back(); cnt++;
        for (int y : nb[x]) if (in[y] == stamp) in[y] = -stamp, st.push_back(y);
    }
    return cnt == P.size();
}

void distances(vector<int>& d) {  // exact, for a complete layout
    d.assign(N, INF);
    priority_queue<pair<int, int>, vector<pair<int, int>>, greater<>> pq;
    for (int x = 0; x < N; x++) if (scap[owner[x]] == x) d[x] = 0, pq.push({0, x});
    while (!pq.empty()) {
        auto [dd, x] = pq.top(); pq.pop();
        if (dd > d[x]) continue;
        for (int y : nb[x]) {
            int nd = dd + min(stsize[owner[x]], stsize[owner[y]]);
            if (nd < d[y]) d[y] = nd, pq.push({nd, y});
        }
    }
}

// can free cell y join giant g? (its mirror must be free or already in g, and not seeded elsewhere)
bool giant_usable(const Giant& g, int y) {
    int m = g.map[y];
    if (m < 0 || (seed[y] && seed[y] != g.letter) || (seed[m] && seed[m] != g.letter)) return false;
    return owner[m] < 0 || owner[m] == g.id;
}

// each giant's cells must stay connectable through its cells/usable free cells, with room for its size
bool giants_ok() {
    for (auto& g : giants) {
        int src = -1, tot = 0;
        for (int x = 0; x < N; x++) if (owner[x] == g.id || seed[x] == g.letter) src = x, tot++;
        if (src < 0) {
            for (int x = 0; x < N; x++) g.can[x] = owner[x] < 0 && giant_usable(g, x);
            continue;
        }
        fill(g.can, g.can + N, false);
        vector<int> st = {src};
        g.can[src] = true;
        int reach = 0, got = 0;
        while (!st.empty()) {
            int x = st.back(); st.pop_back(); reach++;
            got += owner[x] == g.id || seed[x] == g.letter;
            for (int y : nb[x])
                if (!g.can[y] && (owner[y] == g.id || (owner[y] < 0 && giant_usable(g, y))))
                    g.can[y] = true, st.push_back(y);
        }
        if (got != tot || reach < g.size) return false;
    }
    return true;
}

// Bound propagation to a fixpoint. Per cell: distance d in [dlo, dhi], state size in [slo, shi].
// For neighbours x, y with w = min(s_x, s_y):  d_x <= d_y + w,  and d_x = d_y + w for some y
// unless x is a capitol. Clue cells have d fixed. Size lower bounds are left in SLO.
int SLO[MAXN];
bool dump_bounds = false;
int fail_cell = -1;
array<int, 4> fail_info;  // last bounds conflict: dlo, dhi, slo, shi
bool bounds_ok() {
    if (!giants_ok()) return false;
    static int dlo[MAXN], dhi[MAXN], slo[MAXN], shi[MAXN];
    static bool cancap[MAXN];
    for (int x = 0; x < N; x++) {
        int o = owner[x];
        if (o >= 0) {
            slo[x] = shi[x] = stsize[o];
            int j = giant_idx(x);
            cancap[x] = scap[o] == x || (j >= 0 && giants[j].map[x] == x);
        } else {
            slo[x] = 1, shi[x] = is_giant_seed(x) ? 0 : maxpiece;
            for (auto& g : giants) if (g.can[x]) shi[x] = max(shi[x], g.size);
            cancap[x] = true;
        }
        if (clue[x] > 0) cancap[x] = false;
        dlo[x] = clue[x] >= 0 ? clue[x] : cancap[x] ? 0 : 1;
        dhi[x] = clue[x] >= 0 ? clue[x] : (o >= 0 && scap[o] == x) ? 0 : INF;
    }
    for (int it = 0, changed = 1; changed && it < 400; it++) {
        changed = 0;
        for (int x = 0; x < N; x++) {
            int best = INF;
            for (int y : nb[x]) {
                int wlo = min(slo[x], slo[y]), whi = min(shi[x], shi[y]);
                best = min(best, dlo[y] + wlo);
                if (dhi[y] < INF && dhi[y] + whi < dhi[x]) dhi[x] = dhi[y] + whi, changed = 1;
                if (dlo[x] - whi > dlo[y]) dlo[y] = dlo[x] - whi, changed = 1;
                if (dhi[y] < INF) {
                    int t = dlo[x] - dhi[y];
                    if (t > slo[x]) slo[x] = t, changed = 1;
                    if (t > slo[y]) slo[y] = t, changed = 1;
                }
            }
            if ((!cancap[x] || dlo[x] > 0) && best > dlo[x] && best < INF) dlo[x] = best, changed = 1;
            if (dlo[x] > dhi[x] || slo[x] > shi[x]) {
                fail_cell = x, fail_info = {dlo[x], dhi[x], slo[x], shi[x]};
                return false;
            }
        }
    }
    copy(slo, slo + N, SLO);
    if (dump_bounds) {
        dump_bounds = false;
        puts("root bounds: size_lo  d_lo..d_hi");
        for (int r = 0; r < n; r++) {
            for (int c = 0; c < n; c++) {
                int x = r * n + c;
                printf("%3d %3d..%-4s|", slo[x], dlo[x], dhi[x] >= INF ? "-" : to_string(dhi[x]).c_str());
            }
            puts("");
        }
        fflush(stdout);
    }
    return true;
}

void print_solution() {
    vector<int> d;
    distances(d);
    string syms = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
    printf("== solution %lld (nodes %lld)\n", sols, nodes);
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            int x = r * n + c;
            printf("%c%c", syms[owner[x] % syms.size()], scap[owner[x]] == x ? '*' : ' ');
        }
        puts("");
    }
    long long ans = 0;
    for (int r = 0; r < n; r++) {
        long long s = 0;
        for (int c = 0; c < n; c++) printf("%3d", stsize[owner[r * n + c]]), s += stsize[owner[r * n + c]];
        printf("   | %lld\n", s);
        ans += s * s;
    }
    printf("answer: %lld\n", ans);
    fflush(stdout);
}

void search();

int place(const vector<int>& P, int k, const int* slo) {  // k: the symmetry type P was grown under
    for (int x : P) if ((int)P.size() < slo[x]) return 0;
    int ft = -1;
    int cap = sym(P, &ft);
    if (cap == -2 || ft != k || !connected(P)) return 0;
    for (int x : P) {
        for (auto& g : giants) {
            int m = g.map[x];
            if (m >= 0 && (owner[m] == g.id || seed[m] == g.letter)) return 0;
        }
        if (clue[x] == 0 && cap != x) return 0;
        if (cap == x && clue[x] > 0) return 0;
    }
    int id = stsize.size();
    stsize.push_back(P.size()), scap.push_back(cap);
    for (int x : P) owner[x] = id;
    free_cnt -= P.size();
    if (bounds_ok()) search();
    free_cnt += P.size();
    for (int x : P) owner[x] = -1;
    stsize.pop_back(), scap.pop_back();
    return 1;
}

bool giants_complete() {
    for (auto& g : giants) {
        vector<int> S;
        for (int x = 0; x < N; x++) if (owner[x] == g.id) S.push_back(x);
        if ((int)S.size() != g.size || !connected(S)) return false;
        int cap = sym(S);
        if (cap == -2) return false;
        scap[g.id] = cap;
    }
    return true;
}

void search() {
    if (sols >= maxsols) return;
    vector<int> slo(SLO, SLO + N);  // this node's size lower bounds (children overwrite SLO)
    if (++nodes % 100000 == 0) fprintf(stderr, "nodes %lld, free %d\n", nodes, free_cnt);
    // branch on the most enclosed free cell (fewest free neighbours; clue cells first on ties).
    // Every state containing f is enumerated, so any choice of f is complete and duplicate-free.
    int f = -1, best = INF;
    for (int x = 0; x < N; x++)
        if (owner[x] < 0) {
            int k = 0;
            for (int y : nb[x]) k += owner[y] < 0;
            k = k * 2 + (clue[x] < 0);
            if (k < best) best = k, f = x;
        }
    if (f < 0) {
        if (giants_complete()) {
            vector<int> d;
            distances(d);
            bool ok = true;
            for (int x = 0; x < N; x++) ok &= clue[x] < 0 || d[x] == clue[x];
            if (ok) sols++, print_solution();
        }
        for (auto& g : giants) scap[g.id] = -1;
        return;
    }
    for (auto& g : giants) {
        if (g.count < g.size && giant_usable(g, f)) {
            owner[f] = g.id, g.count++, free_cnt--;
            if (bounds_ok()) search();
            owner[f] = -1, g.count--, free_cnt++;
        }
    }
    if (is_giant_seed(f)) return;
    // Enumerate symmetric states containing f directly: for each lattice symmetry op, grow
    // connected sets of its orbits (Redelmeier on orbits). A state is accepted only under its
    // first symmetry type (R, V, H, D, A in sym()), so each one is produced once.
    const int* gm;
    vector<char> seen(N);
    vector<int> P;
    auto usable = [&](int x) {
        return owner[x] < 0 && gm[x] >= 0 && owner[gm[x]] < 0 && !is_giant_seed(x) && !is_giant_seed(gm[x]);
    };
    auto rep = [&](int x) { return min(x, gm[x]); };
    auto mix = [](char s, char t) { return s && t && s != t ? -1 : s ? s : t; };
    for (auto& [k, M] : OPS) {
        gm = M.data();
        if (sols >= maxsols) return;
        if (!usable(f)) continue;
        int g = gm[f];
        if (abs(f / n - g / n) + abs(f % n - g % n) + 1 > maxpiece) continue;
        fill(seen.begin(), seen.end(), 0);
        function<void(vector<int>&, char)> rec = [&](vector<int>& U, char sd) {
            while (!U.empty() && sols < maxsols) {
                int u = U.back(); U.pop_back();
                int gu = gm[u], us = u == gu ? 1 : 2;
                char s2 = mix(mix(sd, seed[u]), seed[gu]);
                if (s2 == -1 || (int)P.size() + us > maxpiece) continue;
                P.push_back(u);
                if (us == 2) P.push_back(gu);
                vector<int> U2 = U, added;
                for (int x : {u, gu})
                    for (int y : nb[x])
                        if (usable(y) && !seen[rep(y)]) seen[rep(y)] = 1, U2.push_back(rep(y)), added.push_back(rep(y));
                int cnt = 0;
                if (s2) for (int x : P) cnt += seed[x] == s2;
                if (!s2 || cnt == seed_total[(int)s2]) place(P, k, slo.data());
                rec(U2, s2);
                for (int y : added) seen[y] = 0;
                P.resize(P.size() - us);
            }
        };
        vector<int> U = {rep(f)};
        seen[rep(f)] = 1;
        rec(U, 0);
    }
}

int main(int argc, char** argv) {
    if (argc > 1) maxsols = atoll(argv[1]);
    if (argc > 2) maxpiece = atoi(argv[2]);
    string mode = argc > 3 ? argv[3] : "";
    if (mode == "ex") n = 5, N = 25, CL = EX;
    dump_bounds = mode == "bounds";
    for (int k = 0; k < 5; k++) {
        int lo = k == 3 ? 1 - n : 0, hi = k == 3 ? n - 1 : 2 * n - 2;
        for (int a = lo; a <= hi; a++)
            for (int b = 0; b <= (k == 0 ? 2 * n - 2 : 0); b++) OPS.push_back({k, lattice_map(k, a, b)});
    }
    for (int x = 0; x < N; x++) {
        clue[x] = -1;
        int r = x / n, c = x % n;
        if (r > 0) nb[x].push_back(x - n);
        if (r < n - 1) nb[x].push_back(x + n);
        if (c > 0) nb[x].push_back(x - 1);
        if (c < n - 1) nb[x].push_back(x + 1);
    }
    for (auto& [p, v] : CL) clue[p.first * n + p.second] = v;
    fill(giant_of, giant_of + 128, -1);
    vector<string> g;
    string line;
    while ((int)g.size() < n && getline(cin, line)) {
        string t;
        for (char ch : line) if (!isspace((unsigned char)ch)) t += ch;
        if (t.empty() || t[0] == '#') continue;
        if (t.rfind("giant", 0) == 0) {
            istringstream is(line);
            string w, op;
            Giant gi;
            int a, b = 0;
            is >> w >> gi.letter >> gi.size >> op >> a >> b;
            gi.map = lattice_map(string("RVHDA").find(op[0]), a, b);
            giant_of[(int)gi.letter] = giants.size();
            giants.push_back(gi);
            continue;
        }
        if ((int)t.size() != n) { fprintf(stderr, "bad line: %s\n", line.c_str()); return 1; }
        g.push_back(t);
    }
    if ((int)g.size() != n) { fprintf(stderr, "need %d rows\n", n); return 1; }
    map<char, vector<int>> fixed;
    for (int x = 0; x < N; x++) {
        char ch = g[x / n][x % n];
        owner[x] = -1, seed[x] = 0;
        if (ch == '.') free_cnt++;
        else if (islower((unsigned char)ch)) seed[x] = ch, seed_total[(int)ch]++, free_cnt++;
        else fixed[ch].push_back(x);
    }
    for (auto& [ch, S] : fixed) {
        int cap = sym(S);
        if (!connected(S) || cap == -2) {
            fprintf(stderr, "fixed state '%c' is %s\n", ch, connected(S) ? "not symmetric" : "disconnected");
            return 1;
        }
        for (int x : S) owner[x] = stsize.size();
        stsize.push_back(S.size()), scap.push_back(cap);
    }
    for (auto& gi : giants) {
        gi.id = stsize.size();
        stsize.push_back(gi.size), scap.push_back(-1);
    }
    if (free_cnt == 0) {
        vector<int> d;
        distances(d);
        int bad = 0;
        for (int x = 0; x < N; x++)
            if (clue[x] >= 0 && d[x] != clue[x])
                printf("clue (%d,%d)=%d but d=%d\n", x / n, x % n, clue[x], d[x]), bad++;
        sols++;
        print_solution();
        printf(bad ? "INVALID (%d clue mismatches)\n" : "VALID\n", bad);
        return 0;
    }
    if (!bounds_ok()) {
        if (fail_cell < 0) puts("pruned at root (giant cannot connect / fit)");
        else printf("pruned at root: cell (%d,%d) d in [%d,%d], size in [%d,%d]\n", fail_cell / n, fail_cell % n,
                    fail_info[0], fail_info[1], fail_info[2], fail_info[3]);
        return 0;
    }
    search();
    printf("done: %lld solution(s), %lld nodes\n", sols, nodes);
}
