// The finite check of Section 8 of the paper: three letters, all exponents from 2+ to below 3.
//
//     g++ -O2 -std=c++17 -o three_letters three_letters.cc && ./three_letters
//
// For each of the 128 match sequences and for 2+ alone, the program compares the fee with the gap
// at every kind of fresh edge. It assumes what the section proves by hand: Lemma 11 (growth), Lemma
// 12 (words after a given history), Lemma 13 (gaps) and Lemma 14 (payers).
//
// Arithmetic: 128-bit integers in units of 10^-18. Upper bounds are rounded up, lower bounds down.
// All fees and gaps are shares of W_k, where k letters remain after the first c(N) letters.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef __int128 Num;
typedef string Word;  // letters '0' and '1' of S, and 'o'

const Num ONE = 1000000000000000000LL;
Num up(Num a, Num b) { return (a * b + ONE - 1) / ONE; }           // product, rounded up
Num down(Num a, Num b) { return a * b / ONE; }                     // product of numbers >= 0
Num ratio_up(long long a, long long b) { return (ONE * a + b - 1) / b; }

// Lemma 11: lam = 2/5, and the shares of the words that go on with a given letter.
const Num SAME_MAX = ONE / 1000 * 295, SAME_MIN = ONE / 1000 * 246;    // the last letter again
const Num OTHER_MAX = ONE / 1000 * 377, OTHER_MIN = (ONE - SAME_MAX) / 2;  // another letter
const Num RATIO_MIN = ONE / 1000 * 363;                            // W_(k-1)/W_k for k >= 2
const Num REST = ONE / 1000000000;  // more than all terms with m >= CUT or a >= CUT in one sum
const int EXACT = 20, CUT = 40, LIST = 15, KNOWN = 9;

int c_[EXACT + 1];                  // the match sequence
Num lam_[400];                      // upper bounds for powers of 2/5
Num hat[CUT];                       // hat[r] >= (words without powers of period 1, 2) * (2/5)^r
long long W[14];                    // exact counts for the present sequence

int c(int p) { return p <= EXACT ? c_[p] : p + c_[EXACT] - EXACT; }  // a lower bound for p > 20
int excess(int p) { return c(p) - p; }
Num lam(int e) { return lam_[min(e, 399)]; }

/* ---------------------------------------- words ---------------------------------------- */

bool ends_in_power(const Word& w) {
  int n = w.size();
  for (int p = 1; p + c(p) <= n; p++) {
    int d = 0;
    while (d < c(p) && w[n - 1 - d] == w[n - 1 - d - p]) d++;
    if (d == c(p)) return true;
  }
  return false;
}

bool aligned(int N) { return c(N) == 2 * N; }

bool good(const Word& w) {
  for (size_t n = 1; n <= w.size(); n++)
    if (ends_in_power(w.substr(0, n))) return false;
  return true;
}

long long count_good(Word& w, int k) {
  if (k == 0) return 1;
  long long t = 0;
  for (char x : {'0', '1', 'o'}) {
    w.push_back(x);
    if (!ends_in_power(w)) t += count_good(w, k - 1);
    w.pop_back();
  }
  return t;
}

void require(bool b, const char* what, const Word& w) {
  if (!b) { printf("FAILED: %s, word %s\n", what, w.c_str()); exit(1); }
}

/* ------------------------------ Lemma 12: words after a history ------------------------------ */

// Upper bound for F_(k-n)(l p)/W_k for all k >= n = |p| >= 2, where w = l p.
Num share(const Word& w) {
  int n = w.size() - 1, dead = 0;
  Num rest = ONE;
  for (char x : {'0', '1', 'o'})
    if (ends_in_power(w + x)) { dead++; rest -= x == w.back() ? SAME_MIN : OTHER_MIN; }
  Num last_two = w[n] == w[n - 1] ? SAME_MAX : OTHER_MAX;
  Num general = min(up(last_two, lam(n - 1)), up(rest, lam(n)));       // two or more letters left
  if (n + 1 > 13) return max(general, lam(n));
  return max(general, max(ratio_up(1, W[n]), ratio_up(3 - dead, W[n + 1])));
}

// Lower bound for F_k(h)/W_k for all k >= 1. The word H is a suffix of h. If `open`, then h may be
// longer, and `extra` bounds the cost of the visible periods whose power starts before H. The
// letters in `dead` cannot follow h.
Num lower(const Word& H, bool open, const string& dead, Num extra) {
  int n = H.size();
  Num lost = extra + REST;
  set<Word> list;
  for (char x : dead) list.insert(Word(1, x));
  for (int P = 1; P < n; P++) {                                    // visible periods
    int d = 0;
    while (d + P < n && H[n - 1 - d] == H[n - 1 - d - P]) d++;
    if (d == 0) continue;
    int e = c(P) - d;
    require(e >= 1, "history is good", H);
    if (e > LIST) { lost += lam(e); continue; }
    Word w = H;
    for (int j = 0; j < e; j++) w.push_back(w[w.size() - P]);
    list.insert(w.substr(n));
  }
  vector<Word> middle = {""};                                      // powers s m ..., |s| = a >= 2
  for (int m = 0; m + c(m + 2) <= LIST; m++) {
    vector<Word> next;
    for (const Word& mid : middle) {
      for (int a = 2; a <= n && m + c(a + m) <= LIST; a++) {
        Word w = H.substr(n - a) + mid;
        for (int j = 0; j < c(a + m); j++) w.push_back(w[w.size() - (a + m)]);
        list.insert(w.substr(a));
      }
      for (char x : {'0', '1', 'o'}) next.push_back(mid + x);
    }
    middle = next;
  }
  for (int m = 0; m < CUT; m++)                                    // the longer ones
    for (int a = 2; a < CUT; a++)
      if (a > n ? open : m + c(a + m) > LIST) lost += up(hat[m], lam(c(a + m)));
  int first = 0;
  Word l(1, H.back());
  for (const Word& p : list) {
    bool minimal = good(l + p);
    for (size_t j = 1; j < p.size() && minimal; j++) minimal = !list.count(p.substr(0, j));
    if (!minimal) continue;
    if (p.size() == 1) { first++; lost += p == l ? SAME_MAX : OTHER_MAX; }
    else lost += share(l + p);
  }
  return max((Num)0, min(ONE - lost, ONE / 3 * (3 - first)));      // k >= 2, and k = 1
}

/* ---------------------------------------- fees ---------------------------------------- */

// Words w with r + delta = nu cost at most sum_(r <= nu) hat[r] * lam^step(nu).
int step(int N, int nu) { return N <= KNOWN + 1 ? c(N + 1 + nu) - c(N) : c(nu + 1) - 1; }

// The same for aligned S and every N >= 11, by c(p) >= 2p - 1 for p <= 2N.
int long_step(int, int nu) { return nu <= 10 ? 2 * nu + 1 : nu + 10; }

// The first payer pays for all words with nu >= from.
Num first_fee(int N, int from, int (*cost)(int, int) = step) {
  Num t = REST;
  for (int nu = from; nu < CUT; nu++)
    for (int r = 0; r <= nu; r++) t += up(hat[r], lam(cost(N, nu)));
  return t;
}

// Only the words that end at most `below` - 1 letters after the unit, so r + step(nu) < below.
Num first_fee_below(int N, int from, int below) {
  Num t = 0;
  for (int nu = from; nu < below; nu++)
    for (int r = 0; r <= nu; r++)
      if (r + step(N, nu) < below) t += up(hat[r], lam(step(N, nu)));
  return t;
}

// The second payer pays for the words with nu < moved(N).
int moved(int N) {
  if (c(2) == 4) return aligned(N) && N >= 8 ? 3 : 0;
  int i = excess(N) - 1;
  if (i >= 2) return c(3) == 4 ? 2 : 1;
  return i == 1 && c(N + 1) >= c(4) + 3 ? 1 : 0;
}

// Lemma 14: what a second payer with |S_2(v)| = L receives at most. Here yz = |YZ| and z = |Z|.
Num received(int L) {
  Num best = 0;
  for (int N = 3; N <= EXACT + 1; N++) {                           // the last one stands for N > 20
    int count = N <= EXACT ? moved(N) : c(2) == 4 ? 3 : 2;
    for (int yz = max(0, L - 3); yz < count; yz++) {
      Num t = 0;
      for (int z = 0; z <= yz; z++)
        for (int delta = z; yz - z + delta < count; delta++) {
          int e = c(N + 1 + yz - z + delta) - z - 1 - c(L + 1);
          require(e >= 0, "received costs", "");
          t += lam(e);
        }
      best = max(best, t);
    }
  }
  return best;
}

/* ---------------------------------------- comparisons ---------------------------------------- */

struct Entry { Num gap, fee; Word where; };
map<string, Entry> table;
long comparisons = 0;

void compare(const string& row, Num gap, Num fee, const Word& where) {
  if (fee == 0 && gap >= 0) return;
  comparisons++;
  string w = where + ", c =";
  for (int p = 1; p <= 10; p++) w += " " + to_string(c(p));
  auto it = table.find(row);
  if (it == table.end() || gap - fee < it->second.gap - it->second.fee) table[row] = {gap, fee, w};
}

Word periodic(const Word& block, int n) {
  Word w;
  for (int j = 0; j < n; j++) w.push_back(block[j % block.size()]);
  return w;
}

// The letters y of S. K is S, or its last KNOWN letters. The fee is in units W_(j-c(N)).
void letters_of_S(const Word& K, bool open, int N, Num fee) {
  for (char y : {'0', '1'}) {
    size_t q = K.rfind(y);
    if (q == Word::npos || !good(K + y)) continue;
    int r = K.size() - 1 - q, C = c(r + 1);
    Word h = K + "o" + periodic(K.substr(q + 1) + "o", C - 1);
    require(good(h), "gap word of Lemma 13(e)", h);
    int n = h.size();
    Num gain = lower(h, open, "", open ? lam(n - 1) * 5 / 3 + 1 : 0) * 5 / 2;
    Num loss = REST;
    for (int a = r + 2; open ? a < CUT : a <= (int)K.size() + 1; a++)
      for (int m = 0; m < CUT; m++) loss += up(hat[m], lam(c(a + m) - C));
    const char* row = fee == 0 ? "y in S, no fee" : open ? "y in S, L >= 10" : "y in S, L <= 9";
    compare(row, gain - loss, max((Num)1, up(fee, lam(c(N) - C))),
            string(open ? "S = .." : "S = ") + K);
  }
}

// A family of words that continue So but not oSo: at least gain * W_(k-d) of them.
struct Family { int d; Num gain; };

Num shifted(Num gain, int d) {                                     // unit W_k, for k >= d
  Num g = gain;
  for (int j = 0; j < d; j++) g = down(g, RATIO_MIN);
  return min(g, down(gain, ONE / W[d]));
}

void short_S(const Word& S) {
  int L = S.size(), N = L + 1, i = excess(N) - 1;
  if (S.find('1') == Word::npos) { letters_of_S(S, false, N, 0); return; }
  int from = moved(N);
  Num extra_fee = received(L);
  Num fee = first_fee(N, from) + extra_fee;
  letters_of_S(S, false, N, fee);
  // y = o, Lemma 13(a): F_(k+1)(h), or the sum of F_k(hx) over the letters x that may follow
  Word So = S + "o", h = So + periodic(So, c(N) - 1), next = h + So[i];
  require(good(h) && !good(next) && !good("o" + h), "gap word of Lemma 13(a)", h);
  Num sum = 0;
  for (char x : {'0', '1', 'o'})
    if (good(h + x)) sum += lower(h + x, false, "", 0);
  vector<Family> families = {{0, max(sum, lower(h, false, "", 0) * 5 / 2)}};
  // Lemma 13(b), and (c) for both letters x
  Word h2 = So + periodic("o" + So, c(N + 1));
  if (good(h2)) families.push_back({c(N + 1) - c(N), lower(h2, false, "", 0)});
  if (aligned(N) && c(N + 1) == 2 * N + 1)
    for (char x : {'0', '1'}) {
      Word h3 = So + periodic(string(1, x) + "o" + So, 2 * N + 4);
      require(good(h3) && !good("o" + h3), "gap word of Lemma 13(c)", h3);
      families.push_back({4, lower(h3, false, "", 0)});
    }
  string row = aligned(N) ? (N <= 7 ? "y = o, aligned, N <= 7" : "y = o, aligned, 8 <= N <= 10")
             : i == 0 ? (L <= 4 ? "y = o, i = 0, L <= 4" : "y = o, i = 0, 5 <= L <= 9")
             : i == 1 ? (from ? "y = o, i = 1, L <= 9, moved" : "y = o, i = 1, nothing moved")
                      : "y = o, i >= 2, L <= 9";
  Num gap = 0;
  int last = 0;
  for (const Family& f : families) { gap += shifted(f.gain, f.d); last = max(last, f.d); }
  compare(row, gap, fee, "S = " + S);
  for (int k = 0; k < last; k++) {                                 // some families are still absent
    gap = 0;
    for (const Family& f : families)
      if (f.d <= k) gap += shifted(f.gain, f.d);
    compare(row, gap, first_fee_below(N, from, k + 1) + extra_fee,
            "k = " + to_string(k) + ", S = " + S);
  }
}

void long_S(const Word& T, const vector<Word>& starts, bool only_overlaps) {
  const int N = KNOWN + 2, least = excess(N) - 1;                  // i >= least for all N >= 11
  letters_of_S(T, true, N, first_fee(N, 0));
  for (char s1 : {'0', '1'}) {
    if (least <= 0)
      compare("y = o, i = 0, L >= 10", lower(T + "o", true, string(1, s1), 0) * 5 / 2,
              first_fee(N, 0), "S = .." + T);
    if (least <= 1 && !only_overlaps)
      for (char s2 : {'0', '1'})
        compare("y = o, i = 1, L >= 10",
                lower(T + "o" + s1, true, string(1, s2), lam(11) * 5 / 3 + 1) * 5 / 2,
                first_fee(N, 1), "S = .." + T);
  }
  if (only_overlaps) return;
  Num fee = first_fee(N, c(2) == 4 ? 0 : c(3) == 4 ? 2 : 1);
  for (const Word& start : starts) {                               // S1, or its last 7 letters
    int i = start.size();
    if (i >= 2 && i >= least && good(T + "o" + start + "o"))
      compare("y = o, 2 <= i <= 7, L >= 10", lower(T + "o" + start + "o", true, "", lam(12)), fee,
              "S1 = " + start + ", S = .." + T);
  }
  if (!aligned(N)) return;                                         // Lemma 13(b) and (d), N >= 11
  Num visible = lam(11) * 5 / 3 + 1, rest_fee = first_fee(N, 3, long_step);
  compare("y = o, aligned, c(N+1) = 2N+2", shifted(lower(T + "o", true, "o", visible), 2), rest_fee,
          "S = .." + T);
  compare("y = o, aligned, c(N+1) = 2N+1", shifted(lower(T + "o", true, "0", visible), 4)
          + shifted(lower(T + "o", true, "1", visible), 4), rest_fee, "S = .." + T);
}

void long_start(const vector<Word>& starts) {                      // i >= 8
  Num fee = first_fee(KNOWN + 2, c(2) == 4 ? 0 : c(3) == 4 ? 2 : 1);
  Num visible = excess(KNOWN) >= 2 ? lam(excess(KNOWN)) : OTHER_MAX;
  for (const Word& end : starts)
    if (end.size() == 7)
      compare("y = o, i >= 8, L >= 10", lower(end + "o", true, "", lam(12) + visible), fee,
              "S1 = .." + end);
}

// The counts of words without powers of period 1 and 2, after one letter.
void set_hat(int c2) {
  for (int p = 1; p <= EXACT; p++) c_[p] = p == 1 ? 2 : p == 2 ? c2 : 1000;
  Word a = "0";
  Num words = 1, theta = 0;
  for (int r = 0; r < CUT; r++) {
    if (r <= 12) words = count_good(a, r); else words *= 3;
    hat[r] = words * lam(r);
    theta += up(hat[r], lam(r));
  }
  printf("c(2) = %d: Theta < %.5f\n", c2, (double)(theta + REST) / 1e18);
}

void run(const vector<int>& sequence, bool only_overlaps) {
  for (int p = 1; p <= EXACT; p++) c_[p] = sequence[p];
  Word a = "0", aa = "00";
  for (int k = 0; k <= 13; k++) W[k] = count_good(a, k);
  for (int k = 1; k <= 13; k++) {                                  // Lemma 11 for small k
    require(5 * W[k - 1] <= 2 * W[k], "growth", "");
    long long same = count_good(aa, k - 1);
    require(k < 2 || (246 * W[k] <= 1000 * same && 1000 * same <= 295 * W[k]), "shares", "");
  }
  vector<Word> level = {"0"}, starts;
  for (int L = 1; L <= KNOWN; L++) {
    for (const Word& S : level) short_S(S);                        // S begins with 0, by symmetry
    if (L <= 7)
      for (Word S : level) {
        starts.push_back(S);
        for (char& x : S) x = '0' + '1' - x;
        starts.push_back(S);
      }
    if (L == KNOWN) break;
    vector<Word> next;
    for (const Word& S : level)
      for (char x : {'0', '1'})
        if (!ends_in_power(S + x)) next.push_back(S + x);
    level = next;
  }
  for (const Word& T : level) long_S(T, starts, only_overlaps);
  if (!only_overlaps) long_start(starts);
}

bool report(const char* title) {
  bool ok = true;
  printf("%s\n", title);
  for (auto& [row, e] : table) {
    if (e.gap < e.fee) ok = false;
    printf("  %-28s gap %.4f  fee %.4f  margin %+.4f  at %s\n", row.c_str(), (double)e.gap / 1e18,
           (double)e.fee / 1e18, (double)(e.gap - e.fee) / 1e18, e.where.c_str());
  }
  table.clear();
  return ok;
}

int main() {
  lam_[0] = ONE;
  for (int e = 1; e < 400; e++) lam_[e] = (2 * lam_[e - 1] + 4) / 5;
  // the sequences: ceil(eps p) and floor(eps p) + 1 change only at fractions n/d with d <= 20
  set<vector<int>> sequences[2];                                   // eps <= 1/2 and eps >= 1/2
  for (int d = 1; d <= 2 * EXACT + 1; d++)
    for (int n = 0; n < d; n++) {
      vector<int> s(EXACT + 1);
      for (int p = 1; p <= EXACT; p++) s[p] = p + n * p / d + 1;
      sequences[s[2] - 3].insert(s);
    }
  set_hat(3);
  run(*sequences[0].begin(), true);                                // c(p) = p + 1 for p <= 20
  bool ok = report("Exponent 2+ alone:");
  for (const auto& s : sequences[0]) run(s, false);
  ok = report((to_string(sequences[0].size()) + " sequences, 2+ to 5/2:").c_str()) && ok;
  set_hat(4);
  for (const auto& s : sequences[1]) run(s, false);
  ok = report((to_string(sequences[1].size()) + " sequences, 5/2+ to below 3:").c_str()) && ok;
  printf("%ld comparisons. %s\n", comparisons,
         ok ? "Every gap is larger than the fee." : "FAILURE");
  return ok ? 0 : 1;
}
