# Formalization Status (`DetectionPrecedesProfit`)

**Remaining barriers: 0. None of the 7 compared theorems has an external hypothesis.**

The seven comparisons cover the paper’s four main theorems and three supporting propositions.
Lean 4 proves them all without `sorry` and without `native_decide`. They use only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Main modules |
|---|---|---|---|
| 1 | `model_spec` | proved | `Model` |
| 2 | `constants_spec` | proved | `Constants` |
| 3 | `predictable_gain` | proved | `Rule` |
| 4 | `optimal_rule` | proved | `Rule` |
| 5 | `uniform_trades_and_value` | proved | `CountLimits`, `ExpBound`, `Trades` |
| 6 | `detectable_but_untradable` | proved | `Trades`, `Testing`, `Main` |
| 7 | `hidden_chain_limits` | proved | `Short`, `Second`, `Mixing`, `Chain` |

The proof uses no published result beyond Mathlib. `sources/lean-proof.md` compares it step by step
with the written proof.

## Prior work

Yanick Heurteaux, [An introduction to Mandelbrot cascades](https://arxiv.org/abs/1408.6944)
(2014), gives the total mass recursions in equations (6) and (7) and the moment criterion in
Theorem 3. For the binary cascade with independent weights equally likely to be 1 + θ or 1 − θ,
the criterion for integer r ≥ 2 is 2a_r < 1. In the hidden binary market, fix 0 < θ < 1 and
let μ be the word law after ⌊m/8⌋ steps from a uniform word, with N = 2^m. For each fixed
positive integer r, the paper proves that the normalized power sum `N^(r−1) ∑ᵧ μ(y)^r`
converges to M_r in mean square over the hidden table as m → ∞. It uses M_p in the
critical profit limit.

Ian W. R. Martin and Stefan Nagel, [Market efficiency in the age of big data](https://doi.org/10.1016/j.jfineco.2021.10.006)
(CESifo Working Paper 8015, 2019, Propositions 2 and 4), compare in-sample predictability with
zero expected return for a strategy using estimates from a different date. The DOI identifies
the journal version. In the hidden binary market, detection and trading use the same record.
At fixed 0 < θ < 1 and 0 ≤ c < θ, consistent detection and vanishing optimal expected total profit
coexist along some sequence of horizons exactly when c ≥ θ². Neither reference is a hypothesis
of the Lean proofs.

## Outside the compared statements

- There is no rate of convergence and no error bound for a given `m`. The errors in the lemmas are
  explicit in part, but the compared theorems state limits only.
- The parameters `θ` and `c` are fixed while `m → ∞`. Nothing is claimed for parameters that change
  with `m`.
- Probabilities of events on records are averaged over the hidden table. The limits of the profit and
  of the tests are not stated for a fixed table.
- The constant `C` of `hidden_chain_limits` is shown to exist, and its value is not given.
- The model is a binary market with one hidden table. The theorems say nothing about real markets.
