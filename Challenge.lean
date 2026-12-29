/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# When a detectable inefficiency can be traded: statements

A record has `m` initial signs and `n` later signs, the ticks. Under the fair law `P_0` all of them
are independent and fair. Under `P_θ` a hidden table `H` of independent fair signs, one for each
word of `m` signs, is drawn once. The tick at time `t` is then `H (W_t) * E_t`, where `W_t` is the
word of the `m` signs before it and the noises `E_t` are independent signs of mean `θ`.

A strategy sees only the signs before the tick and a random seed that is independent of the record.
It holds a position `f_t` in `[-1, 1]` and pays `c * |f_t|`. Throughout, `0 < θ < 1` and
`0 ≤ c < θ` are fixed and `m → ∞`, with `N = 2 ^ m`. The main theorem `detectable_but_untradable`
compares two scales for the record length `n = n(m)`, namely `√N` and `s = N ^ (1 - 1 / p)`. Some
tests of the two laws have both error probabilities tending to `0` exactly when `n / √N → ∞`. The
best expected net profit tends to `0` exactly when `n / s → 0`. Some sequence of record lengths has
both properties exactly when `c ≥ θ ^ 2`.

| here | meaning |
| --- | --- |
| `edge θ j` | `g_j = θ tanh (j artanh θ)` |
| `threshold θ c` | `k`, the least `j ≥ 1` with `g_j > c`; `p = k + 1` |
| `agreeProb`, `halfAgree`, `limitMoment` | `b_j`, `a_j`, `M_r` |
| `limitConst θ c` | `B = b_k M_p / p!` |
| `profitScale θ c m`, `load θ c m n` | `s` and `λ = n ^ p / N ^ (p - 1)` |
| `score x t`, `bestRule θ c x t`, `tradeCount θ c x` | `S_t`, `f*_t`, `T_n` |
| `optValue θ c m n` | `V_{m,n}` |

Times are counted from `0`, so they are `t = 0, …, n - 1`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open MeasureTheory Filter Topology

/-! ## Records -/

/-- A sign: `-1` or `+1`, the two units of `ℤ`. -/
abbrev Sign : Type := ℤˣ

/-- The real number `-1` or `1` given by a sign. -/
def signVal (s : Sign) : ℝ := ((s : ℤ) : ℝ)

/-- A word of `m` signs. -/
abbrev Word (m : ℕ) : Type := Fin m → Sign

/-- A record: `m` initial signs followed by `n` scored signs, the ticks. -/
abbrev Record (m n : ℕ) : Type := Fin (m + n) → Sign

/-- A hidden table: one sign for each word of `m` signs. -/
abbrev Table (m : ℕ) : Type := Word m → Sign

/-- The first `m` signs of a record. -/
def start {m n : ℕ} (x : Record m n) : Word m :=
  fun i => x (Fin.castAdd n i)

/-- The tick at time `t`, for `t = 0, …, n - 1`: the sign in place `m + t`. -/
def tick {m n : ℕ} (x : Record m n) (t : Fin n) : Sign :=
  x (Fin.natAdd m t)

/-- The context at time `t`: the `m` signs just before the tick at time `t`, which are in the places
`t, …, t + m - 1`. -/
def context {m n : ℕ} (x : Record m n) (t : Fin n) : Word m :=
  fun i => x ⟨t.val + i.val, (Nat.add_lt_add t.isLt i.isLt).trans_eq (Nat.add_comm n m)⟩

/-- The records `x` and `y` have the same signs before the tick at time `t`. -/
def AgreeBefore {m n : ℕ} (t : Fin n) (x y : Record m n) : Prop :=
  ∀ i : Fin (m + n), i.val < m + t.val → x i = y i

/-! ## The two laws of the record

A law on records is given by its point probabilities. -/

/-- The mean of `F` when the record `x` has probability `P x`. -/
noncomputable def mean {m n : ℕ} (P F : Record m n → ℝ) : ℝ :=
  ∑ x : Record m n, P x * F x

/-- The probability of the event `A` when the record `x` has probability `P x`. -/
noncomputable def prob {m n : ℕ} (P : Record m n → ℝ) (A : Set (Record m n)) : ℝ :=
  ∑ x : Record m n, A.indicator P x

/-- The fair law `P_0`: all `m + n` signs are independent and fair. -/
noncomputable def fairProb (m n : ℕ) : Record m n → ℝ :=
  fun _ => (1 / 2) ^ (m + n)

/-- The probability of the record `x` when the table is `H`. The `m` initial signs are independent
and fair. The tick at time `t` is `H (context x t) * E t`, where the noises `E t` are independent
signs of mean `θ`. So the noise `H (context x t) * tick x t` has probability
`(1 + θ * H (context x t) * tick x t) / 2`. -/
noncomputable def tableProb {m n : ℕ} (θ : ℝ) (H : Table m) (x : Record m n) : ℝ :=
  (1 / 2) ^ m * ∏ t : Fin n, (1 + θ * signVal (H (context x t) * tick x t)) / 2

/-- The mean of `F` over a table of independent fair signs, that is, a uniform table. -/
noncomputable def tableMean {m : ℕ} (F : Table m → ℝ) : ℝ :=
  (∑ H : Table m, F H) / (Fintype.card (Table m) : ℝ)

/-- The law `P_θ` of the record. The table is hidden, so `tableProb` is averaged over it. -/
noncomputable def hiddenProb (θ : ℝ) (m n : ℕ) : Record m n → ℝ :=
  fun x => tableMean fun H : Table m => tableProb θ H x

/-! ## Tests -/

/-- A test of the record: `φ x` in `[0, 1]` is the probability of rejecting the fair law when the
record is `x`. A test without randomization has the values `0` and `1` only. -/
def IsTest {m n : ℕ} (φ : Record m n → ℝ) : Prop :=
  ∀ x, 0 ≤ φ x ∧ φ x ≤ 1

/-- There are tests of `P m` against `Q m`, one for each `m`, for which both error probabilities
tend to `0` as `m → ∞`: rejecting under `P m`, and not rejecting under `Q m`. -/
def CanDetect {n : ℕ → ℕ} (P Q : ∀ m, Record m (n m) → ℝ) : Prop :=
  ∃ φ : ∀ m, Record m (n m) → ℝ, (∀ m, IsTest (φ m)) ∧
    Tendsto (fun m => mean (P m) (φ m)) atTop (𝓝 0) ∧
    Tendsto (fun m => mean (Q m) fun x => 1 - φ m x) atTop (𝓝 0)

/-- The total variation distance `sup_A |P(A) - Q(A)|`, over all sets `A` of records. -/
noncomputable def tvDist {m n : ℕ} (P Q : Record m n → ℝ) : ℝ :=
  ⨆ A : Set (Record m n), |prob P A - prob Q A|

/-! ## Strategies and profit -/

/-- `f ω x t` is the position at time `t` for the record `x` and the random seed `ω`. A strategy has
positions in `[-1, 1]`, and its position at time `t` depends only on the seed and on the signs
before the tick at time `t`. -/
structure IsStrategy.{u} {m n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (f : Ω → Record m n → Fin n → ℝ) : Prop where
  measurable : ∀ x t, Measurable fun ω => f ω x t
  bounded : ∀ ω x t, |f ω x t| ≤ 1
  predictable : ∀ ω x y t, AgreeBefore t x y → f ω x t = f ω y t

/-- The net profit `∑ t, (f_t * X_t - c * |f_t|)` over the whole record, for the positions
`f_t = f x t`, the ticks `X_t` and the unit cost `c`. -/
noncomputable def netProfit {m n : ℕ} (c : ℝ) (f : Record m n → Fin n → ℝ) (x : Record m n) : ℝ :=
  ∑ t : Fin n, (f x t * signVal (tick x t) - c * |f x t|)

/-- The expected net profit under `P_θ` when the seed has law `ρ` and is independent of the record
(and of the hidden table). -/
noncomputable def expectedProfit.{u} {m n : ℕ} {Ω : Type u} [MeasurableSpace Ω] (θ c : ℝ)
    (ρ : Measure Ω) (f : Ω → Record m n → Fin n → ℝ) : ℝ :=
  ∫ ω, mean (hiddenProb θ m n) (netProfit c (f ω)) ∂ρ

/-- `V_{m,n}`: the supremum of the expected net profit over all strategies whose seed has a
probability space in the lowest universe, `Type`. By `optimal_rule`, for `0 < θ < 1` and
`0 ≤ c < θ`, a seed space in a higher universe gives no larger value. The parameters `θ`, `c`, `m`,
`n` are known to the strategy. -/
noncomputable def optValue (θ c : ℝ) (m n : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω)
    (f : Ω → Record m n → Fin n → ℝ),
    IsProbabilityMeasure ρ ∧ IsStrategy f ∧ v = expectedProfit θ c ρ f}

/-! ## The constants -/

/-- `g_j = θ * tanh (j * artanh θ)`. -/
noncomputable def edge (θ : ℝ) (j : ℕ) : ℝ :=
  θ * Real.tanh ((j : ℝ) * Real.artanh θ)

/-- `k`: the least `j ≥ 1` with `g_j > c`. (It is `0` if there is none, which does not happen for
`0 < θ < 1` and `c < θ`.) -/
noncomputable def threshold (θ c : ℝ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ c < edge θ j}

/-- `b_j = ((1 + θ) ^ j + (1 - θ) ^ j) / 2 ^ j`. -/
noncomputable def agreeProb (θ : ℝ) (j : ℕ) : ℝ :=
  ((1 + θ) ^ j + (1 - θ) ^ j) / 2 ^ j

/-- `a_j = b_j / 2`. -/
noncomputable def halfAgree (θ : ℝ) (j : ℕ) : ℝ :=
  agreeProb θ j / 2

/-- The recursion for `M_r`, stopped after `s` steps. For `s ≥ r` the value does not depend on `s`,
and it is `M_r`. -/
noncomputable def momentStep (θ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | s + 1, r =>
    if r ≤ 1 then 1 else
      (∑ j ∈ Finset.Ico 1 r, (r.choose j : ℝ) * halfAgree θ j * halfAgree θ (r - j) *
        momentStep θ s j * momentStep θ s (r - j)) / (1 - 2 * halfAgree θ r)

/-- `M_r`: `M_0 = M_1 = 1`, and
`M_r = (∑_{j=1}^{r-1} C(r, j) * a_j * a_{r-j} * M_j * M_{r-j}) / (1 - 2 * a_r)` for `r ≥ 2`. The
theorem `constants_spec` states these equations. -/
noncomputable def limitMoment (θ : ℝ) (r : ℕ) : ℝ :=
  momentStep θ r r

/-- `B = b_k * M_p / p!`, with `p = k + 1`. -/
noncomputable def limitConst (θ c : ℝ) : ℝ :=
  agreeProb θ (threshold θ c) * limitMoment θ (threshold θ c + 1) /
    ((threshold θ c + 1).factorial : ℝ)

/-- `s = N ^ (1 - 1 / p)`, with `N = 2 ^ m` and `p = k + 1`: the record length at which the best
expected net profit has constant order. -/
noncomputable def profitScale (θ c : ℝ) (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ m) ^ (1 - 1 / ((threshold θ c : ℝ) + 1))

/-- `λ = n ^ p / N ^ (p - 1)`, with `N = 2 ^ m` and `p = k + 1`. It equals `(n / s) ^ p`. -/
noncomputable def load (θ c : ℝ) (m n : ℕ) : ℝ :=
  (n : ℝ) ^ (threshold θ c + 1) / ((2 : ℝ) ^ m) ^ threshold θ c

/-! ## The optimal rule -/

/-- `S_t`: the sum of the ticks at the earlier times `i < t` with the same context as time `t`. -/
def score {m n : ℕ} (x : Record m n) (t : Fin n) : ℤ :=
  ∑ i : Fin n with i < t ∧ context x i = context x t, ((tick x i : Sign) : ℤ)

/-- The rule `f*`: the position is the sign of `S_t` when `|S_t| ≥ k`, and `0` otherwise. -/
noncomputable def bestRule (θ c : ℝ) {m n : ℕ} (x : Record m n) (t : Fin n) : ℝ :=
  if (threshold θ c : ℤ) ≤ |score x t| then ((score x t).sign : ℝ) else 0

/-- `T_n = ∑ t, |f*_t|`: the number of ticks at which the rule `f*` trades. -/
noncomputable def tradeCount (θ c : ℝ) {m n : ℕ} (x : Record m n) : ℝ :=
  ∑ t : Fin n, |bestRule θ c x t|

/-! ## The chain of contexts -/

/-- The word that follows `w` when the sign `z` comes next: drop the first sign of `w` and append
`z`. -/
def shift {m : ℕ} (w : Word m) (z : Sign) : Word m :=
  fun i => if h : i.val + 1 < m then w ⟨i.val + 1, h⟩ else z

/-- The matrix `K` for the table `H`: from the word `w`, the sign `z` comes next with probability
`(1 + θ * H w * z) / 2`. -/
noncomputable def chain {m : ℕ} (θ : ℝ) (H : Table m) : Matrix (Word m) (Word m) ℝ :=
  Matrix.of fun w w' => ∑ z : Sign, if w' = shift w z then (1 + θ * signVal (H w * z)) / 2 else 0

/-- The law `u K ^ t` of the word after `t` steps of the chain, from a uniform word. -/
noncomputable def wordLaw {m : ℕ} (θ : ℝ) (H : Table m) (t : ℕ) : Word m → ℝ :=
  Matrix.vecMul (fun _ => (1 / 2) ^ m) (chain θ H ^ t)

/-- `μ = u K ^ ⌊m / 8⌋`. The division `m / 8` of natural numbers rounds down. -/
noncomputable def shortLaw {m : ℕ} (θ : ℝ) (H : Table m) : Word m → ℝ :=
  wordLaw θ H (m / 8)

/-! ## The model and the constants -/

/-- **The model.** Let `0 < θ < 1`.
1. Given the table `H`, the initial word and the noises `H (context x t) * tick x t` have the joint
   law of `m` fair signs and `n` signs of mean `θ`, all independent. This law does not depend on
   `H`, so the initial word and the noises are independent of the table.
2. The laws `P_0` and `P_θ` are probability distributions on records. -/
theorem model_spec (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (m n : ℕ) :
    (∀ (H : Table m) (w : Word m) (e : Fin n → Sign),
      prob (tableProb θ H)
          {x : Record m n | start x = w ∧ ∀ t, H (context x t) * tick x t = e t} =
        (1 / 2) ^ m * ∏ t : Fin n, (1 + θ * signVal (e t)) / 2) ∧
    ((∀ x, 0 ≤ fairProb m n x) ∧ ∑ x, fairProb m n x = 1) ∧
    ((∀ x, 0 ≤ hiddenProb θ m n x) ∧ ∑ x, hiddenProb θ m n x = 1) := by
  sorry

/-- **The constants.** Let `0 < θ < 1` and `c < θ`.
1. `threshold θ c` is the least `j ≥ 1` with `g_j > c`.
2. `g_1 = θ ^ 2`, and `g_j` has a closed form without `tanh`.
3. `limitMoment θ` satisfies the recursion that defines `M_r`, whose denominators are positive. -/
theorem constants_spec (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) :
    IsLeast {j : ℕ | 1 ≤ j ∧ c < edge θ j} (threshold θ c) ∧
    edge θ 1 = θ ^ 2 ∧
    (∀ j, edge θ j = θ * (((1 + θ) ^ j - (1 - θ) ^ j) / ((1 + θ) ^ j + (1 - θ) ^ j))) ∧
    limitMoment θ 0 = 1 ∧ limitMoment θ 1 = 1 ∧
    ∀ r, 2 ≤ r → 0 < 1 - 2 * halfAgree θ r ∧
      limitMoment θ r =
        (∑ j ∈ Finset.Ico 1 r, (r.choose j : ℝ) * halfAgree θ j * halfAgree θ (r - j) *
          limitMoment θ j * limitMoment θ (r - j)) / (1 - 2 * halfAgree θ r) := by
  sorry

/-! ## The predictable gain and the optimal rule -/

/-- **The predictable gain.** Let `0 < θ < 1`, let `z` be a record and let `t` be a time. Let `A` be
the event that the record agrees with `z` before the tick at time `t`.
1. `A` has positive probability under `P_θ`, and the conditional mean of the tick at time `t` given
   `A` is `θ * tanh (S_t * artanh θ)`, with `S_t` computed from `z`.
2. On a second visit, that is, when exactly one earlier time has the same context, the absolute
   value of this conditional mean is `θ ^ 2`. -/
theorem predictable_gain (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) {m n : ℕ} (z : Record m n)
    (t : Fin n) :
    0 < prob (hiddenProb θ m n) {x | AgreeBefore t z x} ∧
    mean (hiddenProb θ m n) ({x | AgreeBefore t z x}.indicator fun x => signVal (tick x t)) =
      θ * Real.tanh ((score z t : ℝ) * Real.artanh θ) *
        prob (hiddenProb θ m n) {x | AgreeBefore t z x} ∧
    ({i : Fin n | i < t ∧ context z i = context z t}.ncard = 1 →
      |θ * Real.tanh ((score z t : ℝ) * Real.artanh θ)| = θ ^ 2) := by
  sorry

/-- **The optimal rule.** Let `0 < θ < 1` and `0 ≤ c < θ`. For all `m` and `n`, the rule `f*` is a
strategy that needs no seed, its expected net profit is the supremum `V_{m,n}`, and no strategy does
better, whatever the probability space of its seed. -/
theorem optimal_rule.{u} (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ)
    (m n : ℕ) :
    IsStrategy (fun (_ : Unit) (x : Record m n) => bestRule θ c x) ∧
    mean (hiddenProb θ m n) (netProfit c (bestRule θ c)) = optValue θ c m n ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → Record m n → Fin n → ℝ),
      IsProbabilityMeasure ρ → IsStrategy f →
        expectedProfit θ c ρ f ≤ mean (hiddenProb θ m n) (netProfit c (bestRule θ c)) := by
  sorry

/-! ## The limits -/

/-- **Uniform formulas for the number of trades and the best profit.** Let `0 < θ < 1` and
`0 ≤ c < θ`. Write `s`, `λ`, `B`, `g_k` for `profitScale`, `load`, `limitConst` and
`edge θ (threshold θ c)`. As `m → ∞`:
1. `E_θ T_n = B λ + o(1)`, uniformly over all `n ≤ m s`.
2. `V_{m,n} = (g_k - c) B λ + o(1)`, uniformly over all `n ≤ m s`.
3. If `n = n(m) ≤ m s` for all large `m` and `λ → ∞`, then `T_n / λ → B` and
   `G_n(f*) / λ → (g_k - c) B` in `P_θ`-probability. -/
theorem uniform_trades_and_value (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c)
    (hc : c < θ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ m * profitScale θ c m →
      |mean (hiddenProb θ m n) (tradeCount θ c) - limitConst θ c * load θ c m n| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ m * profitScale θ c m →
      |optValue θ c m n -
        (edge θ (threshold θ c) - c) * limitConst θ c * load θ c m n| < ε) ∧
    ∀ n : ℕ → ℕ, (∀ᶠ m : ℕ in atTop, (n m : ℝ) ≤ m * profitScale θ c m) →
      Tendsto (fun m => load θ c m (n m)) atTop atTop →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m => prob (hiddenProb θ m (n m))
          {x | ε ≤ |tradeCount θ c x / load θ c m (n m) - limitConst θ c|}) atTop (𝓝 0) ∧
        Tendsto (fun m => prob (hiddenProb θ m (n m))
          {x | ε ≤ |netProfit c (bestRule θ c) x / load θ c m (n m) -
            (edge θ (threshold θ c) - c) * limitConst θ c|}) atTop (𝓝 0) := by
  sorry

/-- **When a detectable inefficiency can be traded.** Let `0 < θ < 1` and `0 ≤ c < θ`, write
`N = 2 ^ m`, and let `n = n(m)` be any sequence of record lengths. All limits are as `m → ∞`.
1. Some tests of `P_0` against `P_θ` have both error probabilities tending to `0` if and only if
   `n / √N → ∞`. In that case there are such tests without randomization: reject on a set `R m`.
2. If `n / √N → 0`, the total variation distance between `P_0` and `P_θ` tends to `0`.
3. The best expected net profit `V_{m,n}` tends to `0` if and only if `n / s → 0`.
4. If `λ → κ` with `0 < κ < ∞`, then `V_{m,n} → κ (g_k - c) B`.
5. If `n / s → ∞`, then `V_{m,n} → ∞`, and the net profit of the rule `f*` tends to `+∞` in
   `P_θ`-probability.
6. Detection and `V_{m,n} → 0` hold together if and only if `n / √N → ∞` and `n / s → 0`.
7. Some sequence `n` has detection and `V_{m,n} → 0` together if and only if `c ≥ θ ^ 2`. The same
   holds for sequences with `n(m) ≥ 1` for all `m`. -/
theorem detectable_but_untradable (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c)
    (hc : c < θ) :
    (∀ n : ℕ → ℕ,
      (CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ↔
        Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop) ∧
      (Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop →
        ∃ R : ∀ m, Set (Record m (n m)),
          Tendsto (fun m => prob (fairProb m (n m)) (R m)) atTop (𝓝 0) ∧
          Tendsto (fun m => prob (hiddenProb θ m (n m)) (R m)ᶜ) atTop (𝓝 0))) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop (𝓝 0) →
      Tendsto (fun m => tvDist (fairProb m (n m)) (hiddenProb θ m (n m))) atTop (𝓝 0)) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0) ↔
      Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0)) ∧
    (∀ κ : ℝ, 0 < κ → ∀ n : ℕ → ℕ, Tendsto (fun m => load θ c m (n m)) atTop (𝓝 κ) →
      Tendsto (fun m => optValue θ c m (n m)) atTop
        (𝓝 (κ * (edge θ (threshold θ c) - c) * limitConst θ c))) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop atTop →
      Tendsto (fun m => optValue θ c m (n m)) atTop atTop ∧
      ∀ A : ℝ, Tendsto (fun m => prob (hiddenProb θ m (n m))
        {x | netProfit c (bestRule θ c) x ≤ A}) atTop (𝓝 0)) ∧
    (∀ n : ℕ → ℕ,
      (CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ∧
          Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0)) ↔
        (Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop ∧
          Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0))) ∧
    ((∃ n : ℕ → ℕ,
        CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ∧
        Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0)) ↔ θ ^ 2 ≤ c) ∧
    ((∃ n : ℕ → ℕ, (∀ m, 1 ≤ n m) ∧
        CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ∧
        Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0)) ↔ θ ^ 2 ≤ c) := by
  sorry

/-- **The hidden transition matrix.** Let `0 < θ < 1` and write `N = 2 ^ m`. The table `H` is
uniform, `K` is `chain θ H` and `μ` is `shortLaw θ H`. As `m → ∞`:
1. There is one real constant `C`, which may depend on `θ`, such that for every `r ≥ 1` the mean
   over `H` of `N ^ (r - 1) * ∑ y, sup |K ^ t (x, y) - μ y| ^ r` tends to `0`. The supremum is over
   all words `x` and all integers `t ≥ C m`, and it is taken before the sum over `y`. It is a
   supremum of numbers in `[0, 1]`, since `K ^ t (x, y)` and `μ y` are probabilities.
2. For every `r ≥ 1`, `N ^ (r - 1) * ∑ y, μ y ^ r` tends to `M_r` in mean square over `H`. -/
theorem hidden_chain_limits (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      Tendsto (fun m : ℕ => ((2 : ℝ) ^ m) ^ (r - 1) * tableMean fun H : Table m =>
        ∑ y : Word m, ⨆ i : Word m × {t : ℕ // C * m ≤ t},
          |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ r) atTop (𝓝 0)) ∧
    ∀ r : ℕ, 1 ≤ r →
      Tendsto (fun m : ℕ => tableMean fun H : Table m =>
        (((2 : ℝ) ^ m) ^ (r - 1) * ∑ y : Word m, shortLaw θ H y ^ r - limitMoment θ r) ^ 2)
        atTop (𝓝 0) := by
  sorry

end DetectionPrecedesProfit
