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
# Definitions: a hidden binary market with trading costs

The definitions used by the compared theorems. `Challenge.lean` holds the same text, and its header
describes the model.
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

end DetectionPrecedesProfit
