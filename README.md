# When detection precedes profit (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A market produces a record of signs. The first `m` signs are fair and independent. After that, each
sign, a *tick*, is either fair as well (the law `P_0`), or it follows a hidden rule (the law `P_θ`). Under
the hidden rule, a table with one fair sign for each of the `N = 2^m` words of `m` signs is drawn once.
Each tick is the table entry of the `m` signs before it, its *context*, times an independent sign of
mean `θ`.

Can one tell from `n` ticks that a hidden rule is at work? And can one earn money from it, when
holding a position `f` in `[-1, 1]` costs `c |f|` per tick? This package answers both questions for fixed
`0 < θ < 1` and `0 ≤ c < θ`, as `m → ∞`. Detection is possible exactly when `n / √N → ∞`. The best expected
net profit over the whole record tends to `0` exactly when `n / s → 0`, for a second scale `s` that
depends on `c`. There are record lengths with detection and a vanishing best expected profit exactly
when `c ≥ θ²`.
The number `θ²` is the size of the predictable gain on the second visit to a context.

## Scope and Verified Claims

The package proves **7 of 7** compared statements. They comprise the paper’s four main theorems
and three supporting propositions. The list below follows the comparison order, with the constants
before the prediction formula. The seven Lean declarations are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. There is no `sorry` outside `Challenge.lean` and no
`native_decide`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. `Verify.lean`
prints the axioms of 709 theorems. `Sanity.lean` has 118 theorems, with a passing and a failing test
for each definition, witnesses for the hypotheses, and lemmas for these. No theorem has an external
hypothesis.

The statements use this notation:

- `S_t` is the sum of the earlier ticks with the same context as time `t`.
- `g_j = θ tanh(j artanh θ)`, and `k` is the least `j ≥ 1` with `g_j > c`.
- `f*` is the rule with the position `sign(S_t)` if `|S_t| ≥ k`, and `0` otherwise.
- `b_j = ((1+θ)^j + (1-θ)^j) / 2^j` and `a_j = b_j / 2`. The numbers `M_r` are given by `M_0 = M_1 = 1` and
  `M_r = (Σ_{j=1}^{r-1} C(r,j) a_j a_{r-j} M_j M_{r-j}) / (1 - 2 a_r)` for `r ≥ 2`.
- `p = k + 1`, `s = N^(1-1/p)`, `λ = n^p / N^(p-1) = (n/s)^p` and `B = b_k M_p / p!`.
- `V_{m,n}` is the supremum of the expected net profit over all strategies under `P_θ`.

1. `model_spec`. Let 0 < θ < 1. For every table H, the initial word and the noises (table entry
   times tick) have the joint law of m fair signs and n signs of mean θ, all independent. This law
   does not depend on H. The fair law P_0 and the hidden-table law P_θ are probability distributions
   on records.
2. `constants_spec`. Let 0 < θ < 1 and c < θ, and put g_j = θ tanh(j artanh θ). The least j ≥ 1 with
   g_j > c exists, and it is k. Moreover g_1 = θ², g_j = θ((1+θ)^j - (1-θ)^j)/((1+θ)^j + (1-θ)^j)
   for all j ≥ 0, and the numbers M_r satisfy their recursion, with M_0 = M_1 = 1 and positive
   denominators for r ≥ 2.
3. `predictable_gain`. Let 0 < θ < 1. Given the signs before a tick, the conditional mean of the
   tick under P_θ is θ tanh(S artanh θ), where S is the sum of the earlier ticks with the same
   context. When exactly one earlier time has the same context, the absolute value of this mean is
   θ².
4. `optimal_rule`. Let 0 < θ < 1 and 0 ≤ c < θ. For all m and n, the rule f* is a strategy without a
   seed. Its expected net profit under P_θ is the supremum V_{m,n}, and no strategy does better,
   whatever the probability space of its random seed.
5. `uniform_trades_and_value`. Let 0 < θ < 1 and 0 ≤ c < θ. As m → ∞, the expected number of trades
   of f* under P_θ is Bλ + o(1) and V_{m,n} is (g_k - c)Bλ + o(1), both uniformly over all n ≤ m s.
   If n(m) ≤ m s for all large m and λ → ∞, then the number of trades divided by λ tends to B, and
   the net profit of f* divided by λ tends to (g_k - c)B, both in P_θ-probability.
6. `detectable_but_untradable`. Let 0 < θ < 1 and 0 ≤ c < θ, and let n = n(m) be any sequence of
   record lengths, with m → ∞. (1) Some tests of P_0 against P_θ have both error probabilities
   tending to 0 if and only if n/√N → ∞, and then there are such tests without randomization. (2) If
   n/√N → 0, the total variation distance between P_0 and P_θ tends to 0. (3) V_{m,n} → 0 if and
   only if n/s → 0. (4) If λ → κ with 0 < κ < ∞, then V_{m,n} → κ(g_k - c)B. (5) If n/s → ∞, then
   V_{m,n} → ∞ and the net profit of f* tends to +∞ in P_θ-probability. (6) Detection and V_{m,n} →
   0 hold together if and only if n/√N → ∞ and n/s → 0. (7) Some sequence has detection and V_{m,n}
   → 0 together if and only if c ≥ θ², and the same holds for sequences of positive lengths.
7. `hidden_chain_limits`. Let 0 < θ < 1. Let K be the transition matrix of the words for a uniform
   table H, and let μ be the law of the word after ⌊m/8⌋ steps from a uniform word. As m → ∞: there
   is one constant C, which may depend on θ, such that for every integer r ≥ 1 the mean over H of
   N^(r-1) Σ_y sup |K^t(x,y) - μ(y)|^r tends to 0, where the supremum is over all words x and all
   integers t ≥ Cm. For every integer r ≥ 1, N^(r-1) Σ_y μ(y)^r tends to M_r in mean square over H.

For example, `θ = 1/2` and `c = 3/10` give `k = 2`, and the limit in part 4 of item 6 with `κ = 1` is
`5/216` (`critical_profit_example` in `Sanity.lean`).

## How the proof goes

- *One walk.* A table entry that has not been used yet is a fair sign. So a walk through the words
  is like fair coin tossing until it repeats a word. Averaged over the table, a walk of `n` steps from a
  uniform word repeats a word with probability at most `(n+1)n/N`, which tends to `0` when `n` is at
  most a constant times `m`. A walk from any word has a similar bound for a repetition at a given time,
  once it has taken at least a certain constant times `m` steps. This bounds all moments, over the
  table, of the transition probabilities over that many steps or more.
- *The short law.* For a word `y`, `N μ(y)` is a sum of path weights over a binary tree of the walks of
  `⌊m/8⌋` steps that end at `y`. For most words `y` the tree uses distinct table entries, which gives an
  exact recursion for the moments of `N μ(y)` over the table. As `m → ∞` the moment of order `r` tends
  to `M_r`.
- *Mixing.* An identity for one step of two walks gives an integer `ℓ ≥ 1` such that, for `L = ℓ m`, the
  matrix `K^L` is close to the matrix with all rows `μ`: the sum of the squares of the entries of the
  difference, averaged over the table, decays exponentially in `m`. Iteration over blocks of `L` steps
  makes the rows close uniformly, except for a set of tables whose probability decays exponentially.
- *Counting.* The rule `f*` needs at least `k` earlier visits to a context before it trades there, and at
  visit `k + 1` it trades only if the `k` ticks so far agree. So its trades are compared with the
  `(k+1)`-tuples of times that have the same context and whose first `k` ticks agree. Under `P_θ` their mean
  number is `Bλ + o(1)`, uniformly over `n ≤ m s`, and the count is concentrated when `λ → ∞`.
- *Profit.* The posterior mean of a table entry gives the best position at each tick. An exponential
  inequality controls the difference between the realized and the predictable profit.
- *Testing.* The rule without costs serves as a test. In the other direction, the likelihood ratio is
  at most `(1+θ)` to the number of pairs of times with the same context.

`sources/lean-proof.md` describes the proof and compares it with the written one.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `DetectionPrecedesProfit/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Constants.lean`: the constants. `Model.lean`: the two laws. `Rule.lean`: the optimal rule.
- `Tables.lean`, `Strings.lean`, `Walk.lean`, `Contact.lean`, `Power.lean`, `Irregular.lean`: means over
  tables, sums over strings, walks and their repetitions.
- `Tree.lean`, `Short.lean`: the moments of the short law.
- `ChainBasic.lean`, `Step.lean`, `Sibling.lean`, `Second.lean`, `Mixing.lean`, `Chain.lean`: the
  transition matrix.
- `Counts.lean`, `FirstMoment.lean`, `Windows.lean`, `Variance.lean`, `Overlap.lean`, `Mixed.lean`,
  `PerTable.lean`, `Unmarked.lean`, `Averages.lean`, `CountLimits.lean`: tuples of times with the same
  context.
- `ExpBound.lean`, `Trades.lean`, `Testing.lean`, `Null.lean`, `Main.lean`: profit, tests and the main
  theorem.
- `Rates.lean`: sequences with exponential decay.
- `Verify.lean`, `Sanity.lean`, `SanityLimits.lean`: printed axioms, and tests of the definitions and the
  hypotheses.

## Encoding Conventions

- A sign is a unit of the integers. A record is a function on `m + n` places, and times are counted
  from `0`. The context of time `t` is in the places `t, …, t + m - 1`, and the tick is in the place `m + t`.
- A law on records is given by its point probabilities. `P_θ` is the average over all tables.
- A strategy is a function of a random seed, the record and the time. It is measurable in the seed,
  has values in `[-1, 1]`, and gives the same position for two records that agree before the tick. The
  seed is independent of the record.
- "`Y → a` in probability" means that the probability of `|Y - a| ≥ ε` tends to `0` for every `ε > 0`.
  "`Y → +∞` in probability" means that the probability of `Y ≤ A` tends to `0` for every real `A`.
- Limits are along any function `n` from the natural numbers to the natural numbers, so `n(m) = 0` is
  allowed.

## Prior Work and Antecedents

- **Michael Camarri**, *"Asymptotics for k-fold repeats in the birthday problem with unequal probabilities"* (1998, https://statistics.berkeley.edu/sites/default/files/tech-reports/524_0.pdf). Berkeley Technical Report 524. Full text, Section 2, Theorems 2 and 4 and Corollary 5, and Section 3.1, Lemma 10. Camarri studies the power-sum scale for independent draws and separates repeat orders under an atomless limit. The hidden binary market paper treats overlapping words along one trajectory and requires agreement of the first p − 1 ticks at the cost-selected order p.
- **Yanick Heurteaux**, *"An introduction to Mandelbrot cascades"* (2014, `https://arxiv.org/abs/1408.6944`). Full text, equations (6) and (7) and Theorem 3. Section 2 of the written proof adapts Heurteaux’s recursion for total mass at finite depth (equation (6)) to the binary tree of predecessors of a regular word. For a word of length m ≥ 1 regular at depth d ≤ m, tm_treeZ_pow identifies its tree moments with those given by the recursion. For fixed 0 < θ < 1 and each positive integer r, small_treeMoment proves that the moment of order r converges to M_r as the depth grows. This step in the proof of hidden_chain_limits does not assume the general moment criterion of Theorem 3.
- **Ian W. R. Martin and Stefan Nagel**, *"Market efficiency in the age of big data"* (`https://doi.org/10.1016/j.jfineco.2021.10.006`) — CESifo WP 8015 (2019), Propositions 2 and 4. In their Bayesian model the in-sample test rejects with probability tending to one as two dimensions grow proportionally. The strategy using estimates from a different date has zero expected return. The DOI identifies the later journal article.
- **Rui Da, Stefan Nagel, and Dacheng Xiu**, *"The Statistical Limit of Arbitrage"* (`https://doi.org/10.3386/w33070`) — NBER WP 33070 (October 2024), Theorem 2, equations (11) and (12). For factor-neutral portfolios using the specified information, the authors give an asymptotic Sharpe ratio bound and an attaining rule.
- **Sami Küçükoğlu**, *"Beyond Random Walks"* (`https://doi.org/10.21203/rs.3.rs-8027229/v1`) — Public abstract, and search excerpts of the journal version (https://doi.org/10.1016/j.eswa.2026.131776). The abstract describes simulations that compare a rule-based heuristic with a learning agent. Excerpts of the journal version call the trading cost proportional. The citation uses the main title.
- **Miquel Noguer i Alonso**, *"Markets Are Not Random, They Are Hard to Predict"* (`https://arxiv.org/abs/2606.08209`) — Proposition 7.1. Draws the distinction between detectable and exploitable patterns in words. Proposition 7.1 concerns a finite optimal capacity under convex costs.
- **Sotirios D. Nikolopoulos**, *"Spurious Predictability in Financial Machine Learning"* (`https://arxiv.org/abs/2604.15531`) — Section 3, Proposition 1. For a structured Gaussian search, the best in-sample statistic grows with the effective number of trials even under a centered model.
- **Sajad A. Sheikh and Dilawar Ahmad Bhat**, *"Pockets of predictability"* (`https://doi.org/10.1007/s10598-026-09751-2`) — Abstract. The abstract describes a stochastic model in which capital flows toward a trading signal and depletes its excess return. Predictability decays monotonically when capital responds slowly, and fast-responding capital gives crowding cycles. This entry rests on the abstract alone.
- **Jasmina Hasanhodzic, Andrew W. Lo, and Emanuele Viola**, *"A Computational View of Market Efficiency"* (`https://arxiv.org/abs/0908.4580`) — Preprint. Strategies that depend on the m previous observations, with known patterns and no transaction costs. There is no testing problem and no threshold for the record length.
- **Philip Maymin**, *"Markets are efficient if and only if P = NP"* (`https://arxiv.org/abs/1002.2284`) — Question 4 and the knapsack comparison. Maymin studies the computational cost of selecting a set of price histories on which to buy.
- **Geoffrey Wolfer and Aryeh Kontorovich**, *"Minimax Testing of Identity to a Reference Ergodic Markov Chain"* (`https://arxiv.org/abs/1902.00080`) — Preprint. Upper and lower bounds for the sample size of a test that match up to logarithmic factors. There is no reward and no cost.
- **David A. Levin, Robin Pemantle, and Yuval Peres**, *"A Phase Transition in Random Coin Tossing"* (`https://arxiv.org/abs/math/0404098`) — Section 1, Theorem 1.1. A hidden renewal process determines when the biased coin is used. Under specified return conditions, sufficiently strong bias gives singularity relative to fair tosses.
- **William Bialek**, *"Should you believe that this coin is fair?"* (`https://arxiv.org/abs/q-bio/0508044`) — Equation (21) and the following approximation. Bialek estimates the chance of classifying a fair sequence as biased for a prior on time-dependent bias.
- **Junwen Yang, Tianyuan Jin, and Vincent Y. F. Tan**, *"Asymptotically and Minimax Optimal Regret Bounds for Multi-Armed Bandits with Abstention"* (`https://arxiv.org/abs/2402.15127`) — Sections 2 and 3, Theorem 1. In the fixed-regret model, the regret bound for Algorithm 1 involves the minimum of an arm gap and the cost of abstention.
- **Stephen Pasteris, Alberto Rumi, Maximilian Thiessen, Shota Saito, Atsushi Miyauchi, Fabio Vitale, and Mark Herbster**, *"Bandits with Abstention under Expert Advice"* (`https://core.ac.uk/works/298327804`) — NeurIPS 2024, sections 2 and 3, Theorem 3.1. The learner can take a zero-reward action. The expected reward bound compares with feasible combinations of experts.

A search in December 2026 found no work with the criterion `c ≥ θ²` or with an exact limiting profit at
a critical record length. This is not a claim of priority. The search did not cover printed
monographs, paywalled journals without open copies, or unindexed notes.

## Verification

```sh
lake exe cache get
lake build DetectionPrecedesProfit Solution
lake env lean DetectionPrecedesProfit/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/when-detection-precedes-profit

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
