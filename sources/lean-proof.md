# The proof that Lean checks

The Lean proof has the plan of `proof.md`: bound the chance that a walk repeats a word, find the moments of the short law `μ`, show that long walks forget their start, count tuples of times with the same word, and pass from tuples to money and to tests. Four parts take another route: the second moment of a long walk (Section 3), the approximation of the long law (end of Section 3), the first moment of the counts (Section 4) and their concentration (Section 5). No published result is a hypothesis.

Throughout, `0 < θ < 1`, `0 ≤ c < θ`, `N = 2 ^ m`, `q = (1 + θ) / 2`, `ρ = q ^ 2 + (1 - q) ^ 2` and `K` is the matrix of the table `H`. In the names below, `chain θ H` is `K`, `wordLaw θ H t` is `u K ^ t`, `shortLaw θ H` is `μ`, and `tableMean` is the mean over a uniform table. A walk is a string of signs with its first word. `EW θ H a n f` is the sum of `f` over walks of `n` ticks on the table `H` whose first word has the weight `a`, so it is a mean when `a` is a probability law. The compared theorems are in the files that the table names, and the same statements are in `Challenge.lean`.

"Decays exponentially" means: at most `r ^ m` in absolute value for all large `m`, for some `0 < r < 1` (`Small` in `Rates.lean`).

## Correspondence with `proof.md`

"Proved" means that the named theorems prove the step as it is written, possibly with explicit constants. "Replaced" means that Lean uses another statement in its place, which the last column gives.

| Step of `proof.md` | Status | Lean | What Lean proves |
|---|---|---|---|
| Model: contexts form a Markov chain given the table | proved | `EW_last`, `EW_markov` (`Walk.lean`), `chain_pow_mem`, `chain_pow_row_sum` (`ChainBasic.lean`), `mean_hidden` (`Model.lean`) | the word after `n` ticks has the law `a K ^ n`; the Markov property; means under `P_θ` are means over walks and tables |
| §1, unused rows stay independent and fair | proved | `tm_mul_entry`, `tm_mul_of_disjoint`, `tm_mul_pr` (`Tables.lean`), `tm_mul_wt` (`Walk.lean`) | an entry outside a set is independent of functions of the entries in it; ticks from distinct unused words are fair |
| §1, prescribed signs cost a factor each | proved | `SS_prescribed` (`Strings.lean`), `SS_contact`, `EW_contact_le`, `EW_prescribed_le`, `EW_blk_le`, `tm_clean_contact_le` (`Contact.lean`) | the factor `q` per sign on every table, and `1/2` per sign after `m` times without contact |
| §1 (1), a walk from any start | proved | `tm_contact_le` (`Contact.lean`) | for `q ^ R ≤ 1/2` and every `n ≥ 2 R m`, the bound `((n + 1)(f + n) + (m (f + n)) ^ R) / N`, where `f` words are exposed |
| §1, a walk from a uniform start | proved | `tm_unif_contact_le` (`Contact.lean`) | for every `n`, the bound `(n + 1)(f + n) / N` for a contact up to time `n` |
| §1, `J` paths one after the other | proved | `tm_mul_pow_le`, `tm_chain_pow_le`, `tm_wordLaw_pow_le` (`Power.lean`) | bounds for all moments of `K ^ t (x, y)` with `t ≥ 2 R m`, and of `u K ^ t (y)` for every `t` |
| §1 (2), no large probabilities | proved | `small_not_flat` with `Flat` (`Mixing.lean`) | `U = (e / 2) ^ m` for any `e > 1`; the probability of the other tables, times `A ^ m`, decays exponentially for every `A > 0` |
| §2, the backward tree and regular words | proved | `treeZ_succ`, `Reg.depth_unique`, `Reg.pre`, `treeZ_dependsOn`, `tm_treeZ_pow` (`Tree.lean`) | for a word `y` that is regular at depth `d ≤ m`, the moments over the table of `N (u K ^ d)(y)` are the numbers `treeMoment θ d r` |
| §2, the recursion for `D_{r,d}` and `D_{r,d} → M_r` | proved | `treeMoment` (`Tree.lean`), `treeMoment_zero`, `treeMoment_one`, `small_treeMoment` | the recursion is the definition; `D_{0,d} = D_{1,d} = 1`; `D_{r,d} - M_r` decays exponentially in `d` |
| §2 (3), the closed form of `D_{2,h}` | proved | `treeMoment_two` (`Tree.lean`) | the formula for every depth |
| §2, few irregular pairs of words | proved | `sum_bad_pairs`, `not_disjoint_irr`, `not_reg_irr` (`Short.lean`), `SS_irr_le` (`Irregular.lean`) | at most `12 m ^ 2 2 ^ (-(m - d))` of the pairs, for `d < m` |
| §2, irregular pairs contribute little | replaced | `tm_powMean_sq_le` (`Short.lean`) | the moment bound `tm_wordLaw_pow_le` on every pair, in place of (2) on good tables and a deterministic bound on the others |
| §2 (4), the moments `F_r` | replaced | `small_powMean_shortLaw` (`Short.lean`) | `E_H (F_r - M_r) ^ 2` decays exponentially, for every `r`; both limits of (4) follow from this and it is what the later steps use |
| §2, `E_H F_2` against `D_{2,h}` | replaced | `small_powMean_shortLaw` with `r = 2` | the comparison is with `M_2`, not with `D_{2,h}` |
| §3, irregular paths | proved | `tm_irr_le` (`Irregular.lean`) | the bound `(n + 1) n / N + (m + n) ^ 2 / 2 ^ l` for a repeated block of length `l ≥ 1` in a walk of `n` ticks from a uniform word |
| §3 (5), two long paths, and a long and a short path | replaced | `sum_step_mul` (`Step.lean`), `tm_sib_upper`, `tm_sib_lower` (`Sibling.lean`), `tm_sq_upper`, `tm_cross_lower` (`Second.lean`) | see "The second moment of a long walk" below |
| §3, `N E Σ_y (K ^ L (x, y) - μ(y)) ^ 2` is small | proved | `small_hsDist` (`Second.lean`) | for some integer `ℓ ≥ 1`, with `L = ℓ m`, the mean over the table of the sum over all `x` and `y` decays exponentially |
| §3 (6), `D(y)` | replaced | `mixing` (`Mixing.lean`) | see "Mixing" below |
| Companion theorem, both parts | proved | `sup_bound`, `hidden_chain_limits` (`Chain.lean`) | the compared theorem; its constant `C` exists and is not given as `4 R + 3` |
| §4 (7), first part: longer tuples | replaced | `LongBd.EW_CC_le` (`FirstMoment.lean`), `count_limits`, part 2 (`CountLimits.lean`) | the mean of `C_{p+1}` tends to `0`, uniformly over `n ≤ m s`; the proof is by a recursion over the first time |
| §4 (7), second part: the marked count | replaced | `count_limits`, part 1 | the same limit for the count `YY` without conditions on the gaps; see "The counts" below |
| §4, tuples with a short gap or an early first time | replaced | `sum_kernel_le`, `step_bound`, `EW_QQ_unif`, `LongBd.sum_QQ_le` (`FirstMoment.lean`) | these tuples stay in the count; under the bounds `LongBd` with `U ≥ 0`, the recursion gives the main term plus one error `errB` for each of the two possible values of the marks, so `2 errB` for the marked count (`LongBd.EW_YY_le`) |
| §4 (8), short returns | proved | `tm_sum_diag_le` (`Power.lean`), `tm_sum_ret_le` (`FirstMoment.lean`) | the mean over the table of `Σ_y K ^ d (y, y)` is at most `(d + 1) d` for every `d ≥ 1`; the sum of these over `1 ≤ d ≤ T` is at most `T ^ 2 (T + 1)` |
| §4 (9), replacement of the start factors | replaced | `windows_prod` (`Windows.lean`), `EW_YP_ge`, `eH_eq` (`Variance.lean`) | near independence of separated time windows on one table |
| §4 (10), the count without marks | proved | `every_table_CC` (`Unmarked.lean`), `count_limits`, part 4 | `E_θ C_p = M_p λ / p! + o(1)` for every `p ≥ 2`, uniformly over `n ≤ m N ^ (1 - 1 / p)` |
| §5 (11), the second moment | replaced | `YP_var` (`Overlap.lean`), `good_table`, `every_table` (`PerTable.lean`), `count_limits`, part 3 | uniformly over `n ≤ m s`, the mean of the absolute difference between `YY` and `B λ` is at most `o(1) + A (1 + √λ)` |
| §5, pairs that share no time | replaced | `EW_YP_sq_le` (`Variance.lean`) | tuples in windows that share no window contribute at most `eH ^ 2` and a small error |
| §5, pairs that share some times | replaced | `sum_shB_le` (`Overlap.lean`) | let the tuples have `k + 2` windows and share `a` of them, with `1 ≤ a ≤ k + 1`; under the bounds `LongBd` with `η ≤ 1`, and for `W ≥ 1` and `J (T + W) ≤ n` with `J` the number of windows, `J ^ (k + 2) J ^ (k + 2 - a)` times the sum over the two words of the bound `shB` for one pair is at most `n W ^ (k + 2) η ^ (k + 2)` |
| §5 (12), pairs of runs | replaced | `chain_pow_le_geoB`, `cov_le_green`, `sum_green_pow_le`, `sum_cov_pow_le` (`Overlap.lean`) | a bound by sums of `K ^ d (y, z) ≤ q ^ d + q ^ m`, in place of Hölder's inequality |
| §6, the posterior law and `e_t` | proved | `tm_wt_mul_entry`, `mean_mul_tick`, `predictable_gain` (`Rule.lean`) | the conditional mean `θ tanh(S_t artanh θ)`; `|e_t| = θ ^ 2` on a second visit |
| §6, randomization does not help, and `f*` is optimal | proved | `le_gain`, `pos_gain`, `expectedProfit_le`, `optimal_rule` (`Rule.lean`) | the compared theorem |
| §6, `g_j` increases to `θ`, and `k` is finite | proved | `edge_mono`, `edge_lt` (`Rule.lean`), `tendsto_edge`, `threshold_isLeast` (`Constants.lean`) | `g_j` is nondecreasing, below `θ`, and tends to `θ` |
| §6 (13), `V_{m,n} = E A_n` and `A_n ≥ (g_k - c) T_n` | proved | `mean_drift` (`Trades.lean`), `drift_ge` (`ExpBound.lean`), `optValue_eq` (`Counts.lean`) | `A_n` is `drift θ c` |
| §6, trades and gains against marked tuples | proved | `tick_compare`, `trade_compare`, `gain_compare` (`Counts.lean`) | on every string, `|T_n - YY|` and `|A_n - (g_k - c) YY|` are at most `2 (k + 1) C_{p+1}` |
| §6, uniform formulas for `E T_n` and `V_{m,n}` | proved | `trade_limits`, `uniform_trades_and_value` (`Trades.lean`) | the compared theorem, parts 1 and 2 |
| §6, `T_n / λ` and `A_n / λ` in probability | replaced | `trade_limits`, `prob_ratio_tendsto` (`Trades.lean`) | if `n ≤ m s` for all large `m` and `λ → ∞`, convergence of `T_n / λ` and `A_n / λ` in probability from the mean absolute deviation, not from a mean square |
| §6, the martingale part divided by `λ` | replaced | `prob_noise_le` (`Trades.lean`) | an exponential bound from (14) in place of the bound in mean square |
| §6, long records through a prefix | proved | `optValue_mono`, `prob_few_trades_mono`, `load_prefix_tendsto`, `prob_few_trades_tendsto` (`Trades.lean`), `profit_diverges` (`Main.lean`) | `V_{m,n} → ∞`, and `T_n` is at least `B / 2` times `λ` of the prefix with probability tending to `1` |
| §6 (14), the exponential inequality | proved | `hoeffding_sign`, `mean_exp_le`, `mean_exp_hidden` (`ExpBound.lean`) | (14) for every real `v`; the one-step bound comes from Mathlib's form of Hoeffding's lemma, not from the second derivative |
| §6, few profits below `a T_n` | proved | `prob_low_profit` (`ExpBound.lean`) | `P_θ(G_n(f*) ≤ a T_n, T_n ≥ J) ≤ exp(-a ^ 2 J / 2)` with `a = (g_k - c) / 2` |
| §6, the example `5/216` | proved | `limitMoment_two`, `limitMoment_holds`, `edge_holds`, `threshold_holds`, `critical_profit_example` (`Sanity.lean`) | `M_2 = 4/3`, `M_3 = 20/9`, `g_2 = 2/5`, `k = 2` and the product `5/216` |
| §7, the martingale null is `P_0` | proved | `fair_of_martingale` (`Null.lean`), `mean_fair_tick` (`ExpBound.lean`) | a law with a uniform initial word, under which every tick has conditional mean `0` given all the signs before it, is `P_0`, and `P_0` has this property |
| §7, total variation at most `C(n, 2) / N` | proved | `SS_win_repeat`, `mean_fair_npair`, `tvDist_le_choose` (`Null.lean`) | the bound for all `m` and `n`; `detectable_but_untradable` uses `tvDist_le` and `meanPairs_le` instead |
| §7, the test for long records | proved | `exists_detecting_set` (`Testing.lean`), `prob_fair_profit` (`ExpBound.lean`) | the test of `proof.md`, with the same thresholds `√λ'` and `θ ^ 2 / 2` per trade |
| §7, the likelihood ratio | proved | `tm_wt_le`, `hiddenProb_le`, `hiddenProb_eq_fair` (`Testing.lean`) | `P_θ(x) ≤ (1 + θ) ^ {C_2(x)} P_0(x)`, with equality of the laws where `C_2(x) = 0` |
| §7, no detection for bounded `n / √N` | proved | `power_le`, `tendsto_of_canDetect`, `canDetect_iff` (`Testing.lean`) | the power of any randomized test is at most `(1 + θ) ^ J` times its size plus `E_θ C_2 / J`, for `J ≥ 1` |
| §7, `V_{m,n} → 0` exactly when `n / s → 0` | proved | `optValue_tendsto_zero_iff` (`Main.lean`) | the prefix has length `min(n, ⌊s⌋)` in place of `⌊α s⌋` |
| §7, `p > 2` exactly when `c ≥ θ ^ 2`, and the geometric mean | proved | `scale_ratio_tendsto`, `exists_between_scales`, `sq_le_of_between` (`Main.lean`) | the geometric mean of the two scales is rounded up, so that `n ≥ 1` |
| §7, last remark on `p = 2` | proved | `profit_of_canDetect` (`Main.lean`) | for `c < θ ^ 2`, detection implies `V_{m,n} → ∞` and `G_n(f*) → +∞` in `P_θ`-probability |

## The second moment of a long walk

`proof.md` compares two paths with a common end by their earliest alignment. Lean uses an identity for one step instead. Let `w̄` be the word `w` with its first sign changed. For any weights `a`, `b` on words and `m ≥ 1`, `sum_step_mul` says

`Σ_y (aK)(y) (bK)(y) = ρ Σ_w a(w) b(w) + Σ_w a(w) b(w̄) s_H(w)`,

where `s_H(w)` is the probability that the next ticks from `w` and from `w̄` agree. This holds because a word has exactly two predecessors, which differ in their first sign only.

It remains to estimate the last sum, averaged over the table. If two walks end at the words `w` and `w̄`, the end of one of them prescribes the last `m - 1` signs of the other. When no block of length `m - ⌊m/8⌋ - 1` is repeated and the second walk does not meet the first near its end, the prescribed ticks are fair. So the sum is close to `1 / 2`:

- `tm_sib_upper`: for two walks of `t ≥ 2 R m + m` ticks from the same word, summed over all first words, it is at most `1 / 2` and an explicit error;
- `tm_sib_lower`: for a walk of `t` ticks and one of `d` ticks, `d ≤ ⌊m/8⌋` in its use here, from independent uniform words, `N` times the mean is at least `1 / 2` minus an explicit error.

Iterating the identity gives the geometric series with ratio `ρ`, whose sum `(1 / 2) / (1 - ρ)` is `M_2` (`limitMoment_two` in `Step.lean`). This yields `tm_sq_upper` and `tm_cross_lower`, for `m ≥ 3`. With the moments of `μ` for `r = 2` they give `small_hsDist`.

## Mixing

`proof.md` splits off the last `L` steps, applies the Cauchy–Schwarz inequality, and gets the bound (6) for the sum of `D(y)`. Lean iterates the second moment. Let `h_H` be the sum of the squares of the entries of `K ^ L - 1 μ`. A vector with sum `0` is multiplied by `K ^ L` with square norm at most `h_H` times as large (`sq_norm_block`). So after `j` blocks of `L` steps all rows are close: `(K ^ t (x, y) - (u K ^ {j L})(y)) ^ 2 ≤ 2 h_H ^ j` for all `t ≥ j L` (`sq_chain_sub_le`).

Since the mean of `h_H` decays exponentially, `mixing` follows: for every `δ > 0` there are a constant `C` and exceptional sets of tables whose probability decays exponentially, such that for all large `m`, every other table, every `t ≥ C m` and all words, `|K ^ t (x, y) - ν(y)| ≤ δ ^ m`, where `ν = u K ^ {C m}`. Also the sum of `|ν(y) - μ(y)|`, restricted to tables without large probabilities, has a mean that decays exponentially. The approximating law here is `ν`, and `μ` enters only through this last sum. `sup_bound` treats the three kinds of tables and gives `hidden_chain_limits`.

## The counts

For `1 ≤ k`, `YY m k n` counts increasing `(k + 1)`-tuples of times below `n` with the same word whose first `k` ticks agree. At `k = 0` the two sign choices count each singleton twice, so `YY m 0 n s = 2 * n`. It has no condition on the first time or on the gaps, unlike `Y` in `proof.md`. `CC m k n` is the number of all increasing `(k + 2)`-tuples of times with the same word. So with `p = k + 1`, `C_{p+1}` is `CC m k n`. The threshold is written as `k + 1` in the lemmas on counts, which makes it positive.

**From above.** For one table and one word `y`, the mean of a count satisfies a recursion over the first time of the tuple (`EW_QQ_zero`, `EW_QQ_succ`). If all probabilities of `y` after at least `T` ticks are at most `M`, induction gives the bound `C(n, p) M ^ p` times the probability of the marks, and an error with the expected number of short returns (`EW_QQ_after`, `EW_QQ_unif`). This replaces the grouping of a tuple by its short gaps. The short returns are averaged over the table by `tm_sum_ret_le`.

**From below.** The time is split into blocks of `T + W` ticks, each with a gap of `T = C m` ticks and then a window of `W = m ^ (k + 4)` ticks. Only tuples with at most one time in each window are counted (`YP_le_YY`). `windows_prod` shows that the windows are nearly independent, and that each is nearly a walk that starts from `ν`. Let `eH` be the mean that this count would have if the windows were independent and each started from `ν`. It is explicit (`eH_eq`), and `Mixed.eH_near` bounds its distance from `B λ` by errors for the power sums and for the windows. The actual mean is at least `eH` minus a window error (`EW_YP_ge`).

**Concentration.** The second moment of the count in windows is expanded over pairs of tuples (`EW_YP_sq_le`). Pairs without a common window give at most `eH ^ 2` and a window error. Pairs with some common windows, but not all, are negligible (`sum_shB_le`). For pairs with the same windows, the two words are visited within `W` ticks of each other, and `K ^ d (y, z) ≤ q ^ d + q ^ m` controls the finite sums over the distances `0 ≤ d < W`, for `W ≥ 1` and `W ^ 2 q ^ m ≤ 1` (`sum_green_pow_le`, `sum_cov_pow_le`). So the mean squared distance of the count in windows from `eH` is at most a constant times `n ^ p Σ_y Ms(y) ^ p`, plus errors for the overlaps and for the windows (`YP_var`). Here `p` is the order of the tuples, and `Ms(y)` bounds the probabilities of `y` after at least `T` ticks. In `good_table` a further hypothesis on the power sums bounds `n ^ p Σ_y Ms(y) ^ p` by `λ (M_p + Δ)`, with a small `Δ`.

**All tables.** `every_table` combines this with cruder bounds for the rare tables that do not mix or have large probabilities. `count_limits` averages over the table. For all large `m`, uniformly over `n ≤ m s`, its third part bounds the mean of `|YY - B λ|` by `ε + A (1 + √λ)` with `ε → 0`. When `λ → ∞` within this range, this gives the limits in probability after division by `λ`, which is all that Section 6 needs from (11). `count_limits` also has the count without marks. It follows by the same argument with the windows of `Unmarked.lean`, and is equation (10).

At order two the single earlier tick fixes the mark, so agreement imposes no restriction. Thus `YY m 1 n` counts the pairs of times with the same word (`npair_cast`). Section 7 uses this count, and `b_1 = 1`.

## From counts to money and tests

These parts follow `proof.md`. `Rule.lean` computes the posterior mean of a table entry and proves that `f*` is optimal among all strategies with a seed. `Counts.lean` compares, tick by tick, the trades and the predictable gain with the counts. `Trades.lean` gives the uniform formulas. `ExpBound.lean` has the exponential inequality for any law with given conditional means of the ticks. It is used under `P_θ`, and also under `P_0` for the first error of the test.
