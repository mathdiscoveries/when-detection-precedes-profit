/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Main
public import DetectionPrecedesProfit.SanityLimits
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests of the definitions and witnesses for the hypotheses

Every definition has a test that holds and one that fails. Every theorem of `Challenge.lean` has a
witness that satisfies all its hypotheses, and each condition on a sequence inside a conclusion has
a sequence that satisfies it.
-/

@[expose] public section

namespace DetectionPrecedesProfit.Sanity

open DetectionPrecedesProfit MeasureTheory Filter Topology

/-! ## Signs, words and records -/

theorem sign_holds : Fintype.card Sign = 2 := by decide

/-- `0` is not a sign. -/
theorem sign_fails : ¬ ∃ s : Sign, (s : ℤ) = 0 := by decide

theorem signVal_holds : signVal 1 = 1 ∧ signVal (-1) = -1 := by simp [signVal]

theorem signVal_fails : signVal (-1) ≠ 0 := by simp [signVal]

theorem word_holds : Fintype.card (Word 3) = 8 := by simp

theorem word_fails : Fintype.card (Word 3) ≠ 9 := by simp

/-- A record with `2` initial signs and `3` ticks has `5` signs. -/
theorem record_holds : Fintype.card (Record 2 3) = 2 ^ 5 := by simp

theorem record_fails : Fintype.card (Record 2 3) ≠ 2 ^ 3 := by simp

/-- A table for words of `2` signs has `4` entries. -/
theorem table_holds : Fintype.card (Table 2) = 2 ^ 4 := by simp

theorem table_fails : Fintype.card (Table 2) ≠ 2 ^ 2 := by simp

/-- The record `+ - - +` with two initial signs and two ticks. -/
def sample : Record 2 2 := ![1, -1, -1, 1]

theorem start_holds : start sample = ![1, -1] := by decide

theorem start_fails : start sample ≠ ![-1, 1] := by decide

/-- The ticks are the third and the fourth sign. -/
theorem tick_holds : tick sample 0 = -1 ∧ tick sample 1 = 1 := by decide

/-- The tick at time `1` is not the last sign of its context. -/
theorem tick_fails : tick sample 1 ≠ -1 := by decide

/-- The first context is the initial word, and the second one starts one sign later. -/
theorem context_holds : context sample 0 = ![1, -1] ∧ context sample 1 = ![-1, -1] := by decide

theorem context_fails : context sample 1 ≠ ![1, -1] := by decide

/-- The records `+ - - +` and `+ - - -` differ only in the last tick. -/
theorem agreeBefore_holds : AgreeBefore 1 sample ![1, -1, -1, -1] := by
  unfold AgreeBefore
  decide

/-- They differ in a sign before the last tick. -/
theorem agreeBefore_fails : ¬ AgreeBefore 1 sample ![1, -1, 1, 1] := by
  unfold AgreeBefore
  decide

/-! ## The laws of the record -/

theorem mean_holds : mean (fun _ : Record 0 2 => 1 / 4) (fun _ => 3) = 3 := by
  simp only [mean, Finset.sum_const, Finset.card_univ, record_card]
  norm_num
where
  record_card : Fintype.card (Record 0 2) = 4 := by simp

theorem mean_fails : mean (fun _ : Record 0 2 => 1 / 4) (fun _ => 3) ≠ 12 := by
  rw [mean_holds]
  norm_num

/-- The probability of an event as a sum over its records. -/
theorem prob_eq_sum {m n : ℕ} (P : Record m n → ℝ) (A : Finset (Record m n)) :
    prob P (A : Set (Record m n)) = ∑ x ∈ A, P x := by
  rw [prob, Finset.sum_indicator_subset P (Finset.subset_univ A)]

/-- The event that both signs of a record with one initial sign and one tick are `+`. -/
theorem prob_holds : prob (fairProb 1 1) {![1, 1]} = 1 / 4 := by
  have := prob_eq_sum (fairProb 1 1) {![1, 1]}
  rw [Finset.coe_singleton, Finset.sum_singleton] at this
  rw [this, fairProb]
  norm_num

theorem prob_fails : prob (fairProb 1 1) {![1, 1]} ≠ 1 / 2 := by
  rw [prob_holds]
  norm_num

/-- The initial signs count as well: the exponent is `m + n`. -/
theorem fairProb_holds : fairProb 1 2 ![1, 1, 1] = 1 / 8 := by norm_num [fairProb]

theorem fairProb_fails : fairProb 1 2 ![1, 1, 1] ≠ 1 / 4 := by norm_num [fairProb]

/-- The record `+ + -` with one initial sign and two ticks. -/
def upUpDown : Record 1 2 := ![1, 1, -1]

/-- The record `+ + +` with one initial sign and two ticks. -/
def upUpUp : Record 1 2 := ![1, 1, 1]

/-- The record `+ +` with one initial sign and one tick. -/
def upUp : Record 1 1 := ![1, 1]

/-- The record `+ -` with one initial sign and one tick. -/
def upDown : Record 1 1 := ![1, -1]

/-- With the table entry `+` for the word `+`, the noises of the record `+ + -` are `+` and `-`. -/
theorem tableProb_holds :
    tableProb (1 / 2) (fun w : Word 1 => w 0) upUpDown = 3 / 32 := by
  rw [tableProb, Fin.prod_univ_two,
    show context upUpDown 0 0 = 1 by decide,
    show context upUpDown 1 0 = 1 by decide,
    show tick upUpDown 0 = 1 by decide,
    show tick upUpDown 1 = -1 by decide]
  norm_num [signVal]

/-- It is not the probability of three fair signs. -/
theorem tableProb_fails :
    tableProb (1 / 2) (fun w : Word 1 => w 0) upUpDown ≠ 1 / 8 := by
  rw [tableProb_holds]
  norm_num

/-- One entry of a uniform table is a fair sign. -/
theorem tableMean_entry {m : ℕ} (w : Word m) (g : Sign → ℝ) :
    (tableMean fun H : Table m => g (H w)) = (g 1 + g (-1)) / 2 := by
  have h1 : ∑ H : Table m, g (-H w) = ∑ H : Table m, g (H w) :=
    Fintype.sum_equiv (Equiv.neg (Table m)) _ _ fun H => by simp
  have h2 : ∑ H : Table m, (g (H w) + g (-H w)) = ∑ _H : Table m, (g 1 + g (-1)) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    rcases Int.units_eq_one_or (H w) with h | h <;> rw [h]
    rw [neg_neg, add_comm]
  rw [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have hc : (0 : ℝ) < (Fintype.card (Table m) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [tableMean, div_eq_div_iff hc.ne' two_ne_zero]
  linarith

theorem tableMean_holds : (tableMean fun H : Table 1 => signVal (H ![1])) = 0 := by
  rw [tableMean_entry]
  norm_num [signVal]

/-- The square of an entry is always `1`. -/
theorem tableMean_fails : (tableMean fun H : Table 1 => signVal (H ![1]) ^ 2) ≠ 0 := by
  rw [tableMean_entry ![1] fun s => signVal s ^ 2]
  norm_num [signVal]

/-- When both ticks have the context `w`, the table enters through one entry only. -/
theorem hiddenProb_same {m : ℕ} (θ : ℝ) (x : Record m 2) (w : Word m) (h0 : context x 0 = w)
    (h1 : context x 1 = w) :
    hiddenProb θ m 2 x =
      (1 / 2) ^ m * ((1 + θ ^ 2 * (signVal (tick x 0) * signVal (tick x 1))) / 4) := by
  have h : ∀ H : Table m, tableProb θ H x = (fun s : Sign => (1 / 2 : ℝ) ^ m *
      ((1 + θ * signVal (s * tick x 0)) / 2 * ((1 + θ * signVal (s * tick x 1)) / 2))) (H w) := by
    intro H
    rw [tableProb, Fin.prod_univ_two, h0, h1]
  simp only [hiddenProb, h]
  rw [tableMean_entry w fun s : Sign => (1 / 2 : ℝ) ^ m *
    ((1 + θ * signVal (s * tick x 0)) / 2 * ((1 + θ * signVal (s * tick x 1)) / 2))]
  simp only [signVal, one_mul, neg_mul, Units.val_neg, Int.cast_neg]
  ring

/-- In the record `+ + +` the context `+` comes twice, so the two ticks are correlated. -/
theorem hiddenProb_holds : hiddenProb (1 / 2) 1 2 upUpUp = 5 / 32 := by
  rw [hiddenProb_same _ _ ![1] (by decide) (by decide),
    show tick upUpUp 0 = 1 by decide,
    show tick upUpUp 1 = 1 by decide]
  norm_num [signVal]

/-- It would be `1 / 8` if each tick drew a fresh table entry. -/
theorem hiddenProb_fails : hiddenProb (1 / 2) 1 2 upUpUp ≠ 1 / 8 := by
  rw [hiddenProb_holds]
  norm_num

/-! ## Tests and total variation -/

/-- A test may randomize. -/
theorem isTest_holds : IsTest (fun x : Record 1 1 => if tick x 0 = 1 then 1 else 1 / 2) := by
  intro x
  dsimp only
  split_ifs <;> norm_num

theorem isTest_fails : ¬ IsTest (fun x : Record 1 1 => signVal (tick x 0)) := by
  intro h
  have := (h upDown).1
  dsimp only at this
  rw [show tick upDown 0 = -1 by decide] at this
  norm_num [signVal] at this

theorem mean_fairProb_const (m n : ℕ) (a : ℝ) : mean (fairProb m n) (fun _ => a) = a := by
  have h : ((2 : ℝ) ^ (m + n)) * (1 / 2) ^ (m + n) = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [mean, fairProb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, sign_holds]
  push_cast
  rw [← mul_assoc, h, one_mul]

/-- The record with all signs `+`. -/
def allPlus (m n : ℕ) : Record m n := fun _ => 1

/-- The law of the record that is always `allPlus`. -/
noncomputable def plusLaw (m n : ℕ) : Record m n → ℝ :=
  fun x => if x = allPlus m n then 1 else 0

/-- Fair signs can be told apart from a record with all signs `+`. -/
theorem canDetect_holds :
    CanDetect (n := fun _ => 1) (fun m => fairProb m 1) (fun m => plusLaw m 1) := by
  refine ⟨fun m => plusLaw m 1, fun m x => ?_, ?_, ?_⟩
  · dsimp only [plusLaw]
    split_ifs <;> norm_num
  · have h : ∀ m : ℕ, mean (fairProb m 1) (plusLaw m 1) = (1 / 2) ^ (m + 1) := fun m => by
      simp [mean, plusLaw, fairProb]
    simp only [h]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  · have h : ∀ m : ℕ, (mean (plusLaw m 1) fun x => 1 - plusLaw m 1 x) = 0 := fun m => by
      simp [mean, plusLaw]
    simp only [h]
    exact tendsto_const_nhds

/-- No tests tell a law from itself. -/
theorem canDetect_fails (n : ℕ → ℕ) :
    ¬ CanDetect (fun m => fairProb m (n m)) (fun m => fairProb m (n m)) := by
  rintro ⟨φ, -, h1, h2⟩
  have h : ∀ m, mean (fairProb m (n m)) (φ m) +
      mean (fairProb m (n m)) (fun x => 1 - φ m x) = 1 := fun m => by
    conv_rhs => rw [← mean_fairProb_const m (n m) 1]
    simp only [mean, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h3 := h1.add h2
  simp only [h, add_zero] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

theorem univ_one : (Finset.univ : Finset (Record 0 1)) = {![1], ![-1]} := by decide

/-- One fair tick against one tick that is always `+`. -/
theorem tvDist_holds : tvDist (fairProb 0 1) (plusLaw 0 1) = 1 / 2 := by
  have hp : allPlus 0 1 = ![1] := by decide
  have hne : (![-1] : Record 0 1) ≠ ![1] := by decide
  have h : ∀ (P : Record 0 1 → ℝ) (A : Set (Record 0 1)),
      prob P A = A.indicator P ![1] + A.indicator P ![-1] := fun P A => by
    rw [prob, univ_one, Finset.sum_pair hne.symm]
  have hle : ∀ A : Set (Record 0 1),
      |prob (fairProb 0 1) A - prob (plusLaw 0 1) A| ≤ 1 / 2 := by
    intro A
    rw [h, h]
    by_cases a : (![1] : Record 0 1) ∈ A <;> by_cases b : (![-1] : Record 0 1) ∈ A <;>
      simp only [Set.indicator, a, b, ite_true, ite_false, fairProb, plusLaw, hp, hne] <;>
      norm_num [abs_le]
  refine le_antisymm (ciSup_le hle) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup (f := fun A : Set (Record 0 1) =>
    |prob (fairProb 0 1) A - prob (plusLaw 0 1) A|) ⟨1 / 2, ?_⟩ {![1]})
  · rw [h, h]
    simp only [Set.indicator, Set.mem_singleton_iff, hne, ite_true, ite_false, fairProb, plusLaw,
      hp]
    norm_num [abs_of_neg]
  · rintro _ ⟨A, rfl⟩
    exact hle A

/-- The distance is the supremum over events, not twice that number. -/
theorem tvDist_fails : tvDist (fairProb 0 1) (plusLaw 0 1) ≠ 1 := by
  rw [tvDist_holds]
  norm_num

/-! ## Strategies and profit -/

/-- A strategy may draw its position at random and may use the tick before. -/
theorem isStrategy_holds :
    IsStrategy (fun (ω : Bool) (x : Record 1 2) (t : Fin 2) =>
      if ω then signVal (context x t 0) else (1 / 2 : ℝ)) where
  measurable _ _ := measurable_from_top
  bounded ω x t := by
    rcases Int.units_eq_one_or (context x t 0) with h | h <;> cases ω <;>
      norm_num [signVal, h, abs_of_pos]
  predictable ω x y t h := by
    have : context x t 0 = context y t 0 :=
      h ⟨t.val + 0, by omega⟩ (by dsimp only; omega)
    rw [this]

/-- A strategy cannot use the tick that it bets on. -/
theorem isStrategy_fails :
    ¬ IsStrategy (fun (_ : Unit) (x : Record 1 1) (t : Fin 1) => signVal (tick x t)) := by
  intro h
  have h2 := h.predictable () upUp upDown 0 (by unfold AgreeBefore; decide)
  rw [show tick upUp 0 = 1 by decide,
    show tick upDown 0 = -1 by decide] at h2
  norm_num [signVal] at h2

/-- A position above `1` is not allowed. -/
theorem isStrategy_fails_bound :
    ¬ IsStrategy (fun (_ : Unit) (_ : Record 1 1) (_ : Fin 1) => (2 : ℝ)) := by
  intro h
  have := h.bounded () ![1, 1] 0
  norm_num [abs_of_pos] at this

/-- The record `+ +` with no initial signs and two ticks. -/
def pp : Record 0 2 := ![1, 1]

/-- The record `+ -` with no initial signs and two ticks. -/
def pm : Record 0 2 := ![1, -1]

/-- The record `- +` with no initial signs and two ticks. -/
def mp : Record 0 2 := ![-1, 1]

/-- The record `- -` with no initial signs and two ticks. -/
def mm : Record 0 2 := ![-1, -1]

theorem ticks_pp : tick pp 0 = 1 ∧ tick pp 1 = 1 := by decide

theorem ticks_pm : tick pm 0 = 1 ∧ tick pm 1 = -1 := by decide

theorem ticks_mp : tick mp 0 = -1 ∧ tick mp 1 = 1 := by decide

theorem ticks_mm : tick mm 0 = -1 ∧ tick mm 1 = -1 := by decide

/-- The position `-1/2` on the ticks `+ -` wins nothing before costs and pays `1/10` for each unit
of position. -/
theorem netProfit_holds :
    netProfit (1 / 10) (fun _ _ => -(1 / 2)) pm = -(1 / 10) := by
  rw [netProfit, Fin.sum_univ_two, ticks_pm.1, ticks_pm.2]
  norm_num [signVal, abs_of_pos]

theorem netProfit_fails :
    netProfit (1 / 10) (fun _ _ => -(1 / 2)) pm ≠ 1 / 10 := by
  rw [netProfit_holds]
  norm_num

/-- With no initial signs and two ticks, both ticks have the empty context. -/
theorem hiddenProb_zero_two (θ : ℝ) (x : Record 0 2) :
    hiddenProb θ 0 2 x = (1 + θ ^ 2 * (signVal (tick x 0) * signVal (tick x 1))) / 4 := by
  rw [hiddenProb_same θ x ![] (Subsingleton.elim _ _) (Subsingleton.elim _ _), pow_zero, one_mul]

theorem univ_two : (Finset.univ : Finset (Record 0 2)) =
    {pp, pm, mp, mm} := by decide

/-- The expected profit without costs of positions on the two ticks. -/
theorem mean_netProfit_two (θ : ℝ) (f : Record 0 2 → Fin 2 → ℝ)
    (h0 : ∀ x y, f x 0 = f y 0) (h1 : f pp 1 = f pm 1)
    (h2 : f mp 1 = f mm 1) :
    mean (hiddenProb θ 0 2) (netProfit 0 f) =
      θ ^ 2 * (f pp 1 - f mm 1) / 2 := by
  have e : ∀ F : Record 0 2 → ℝ, ∑ x : Record 0 2, F x =
      F pp + (F pm + (F mp + F mm)) := fun F => by
    rw [univ_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
  rw [mean, e]
  simp only [hiddenProb_zero_two, netProfit, Fin.sum_univ_two, zero_mul, sub_zero, ticks_pp.1,
    ticks_pp.2, ticks_pm.1, ticks_pm.2, ticks_mp.1, ticks_mp.2, ticks_mm.1, ticks_mm.2,
    signVal_holds.1, signVal_holds.2]
  rw [h0 pm pp, h0 mp pp, h0 mm pp, ← h1, h2]
  ring

/-- No position on the first tick, then the position given by the first tick. -/
def follow (x : Record 0 2) : Fin 2 → ℝ := ![0, signVal (tick x 0)]

theorem isStrategy_follow : IsStrategy (fun (_ : Unit) (x : Record 0 2) => follow x) where
  measurable _ _ := measurable_const
  bounded _ x t := by
    rcases Int.units_eq_one_or (tick x 0) with h | h <;> fin_cases t <;>
      simp [follow, signVal, h]
  predictable _ x y t h := by
    fin_cases t
    · rfl
    · have : tick x 0 = tick y 0 := h (Fin.natAdd 0 0) (by simp)
      simp [follow, this]

theorem expectedProfit_holds :
    expectedProfit (1 / 2) 0 (Measure.dirac ()) (fun _ x => follow x) = 1 / 4 := by
  rw [expectedProfit, integral_dirac, mean_netProfit_two]
  · rw [show follow pp 1 = 1 by simp [follow, signVal, ticks_pp.1],
      show follow mm 1 = -1 by simp [follow, signVal, ticks_mm.1]]
    norm_num
  · intro x y
    rfl
  · simp [follow, ticks_pp.1, ticks_pm.1]
  · simp [follow, ticks_mp.1, ticks_mm.1]

/-- The expected profit is not `θ`, the profit per tick of a trader who knows the table. -/
theorem expectedProfit_fails :
    expectedProfit (1 / 2) 0 (Measure.dirac ()) (fun _ x => follow x) ≠ 1 / 2 := by
  rw [expectedProfit_holds]
  norm_num

/-- With one repeated context and no cost, the best expected profit is `θ ^ 2`. The bound is over
all strategies, with any seed. -/
theorem optValue_holds : optValue (1 / 2) 0 0 2 = 1 / 4 := by
  have hle : ∀ v ∈ {v : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω)
      (f : Ω → Record 0 2 → Fin 2 → ℝ),
      IsProbabilityMeasure ρ ∧ IsStrategy f ∧ v = expectedProfit (1 / 2) 0 ρ f}, v ≤ 1 / 4 := by
    rintro v ⟨Ω, _, ρ, f, hρ, hf, rfl⟩
    have h : ∀ ω, ‖mean (hiddenProb (1 / 2) 0 2) (netProfit 0 (f ω))‖ ≤ 1 / 4 := by
      intro ω
      rw [mean_netProfit_two (1 / 2) (f ω)
        (fun x y => hf.predictable ω x y 0 fun i hi => absurd hi (by simp))
        (hf.predictable ω _ _ 1 (by unfold AgreeBefore; decide))
        (hf.predictable ω _ _ 1 (by unfold AgreeBefore; decide))]
      have a := abs_le.1 (hf.bounded ω pp 1)
      have b := abs_le.1 (hf.bounded ω mm 1)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    calc expectedProfit (1 / 2) 0 ρ f
        ≤ ‖expectedProfit (1 / 2) 0 ρ f‖ := Real.le_norm_self _
      _ ≤ 1 / 4 * ρ.real Set.univ := norm_integral_le_of_norm_le_const (Eventually.of_forall h)
      _ = 1 / 4 := by simp
  have hmem : (1 / 4 : ℝ) ∈ {v : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω)
      (f : Ω → Record 0 2 → Fin 2 → ℝ),
      IsProbabilityMeasure ρ ∧ IsStrategy f ∧ v = expectedProfit (1 / 2) 0 ρ f} :=
    ⟨Unit, inferInstance, Measure.dirac (), fun _ x => follow x, inferInstance, isStrategy_follow,
      expectedProfit_holds.symm⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

theorem optValue_fails : optValue (1 / 2) 0 0 2 ≠ 0 := by
  rw [optValue_holds]
  norm_num

/-! ## The constants, at `θ = 1/2` and `c = 3/10` -/

theorem edge_holds : edge (1 / 2) 1 = 1 / 4 ∧ edge (1 / 2) 2 = 2 / 5 := by
  rw [edge_eq half_pos' half_lt_one', edge_eq half_pos' half_lt_one']
  norm_num

theorem edge_fails : edge (1 / 2) 2 ≠ 1 / 2 := by
  rw [edge_holds.2]
  norm_num

/-- `threshold` is `2` when `g_1 ≤ c < g_2`. -/
theorem threshold_half {c : ℝ} (hc1 : 1 / 4 ≤ c) (hc2 : c < 2 / 5) : threshold (1 / 2) c = 2 := by
  have h := threshold_isLeast half_pos' half_lt_one' (show c < 1 / 2 by linarith)
  refine le_antisymm (h.2 ⟨by norm_num, by rw [edge_holds.2]; exact hc2⟩) ?_
  obtain ⟨h1, h2⟩ := h.1
  by_contra hlt
  have h3 : threshold (1 / 2) c = 1 := by omega
  rw [h3, edge_holds.1] at h2
  linarith

theorem threshold_holds : threshold (1 / 2) (3 / 10) = 2 :=
  threshold_half (by norm_num) (by norm_num)

/-- At `c = g_1` the inequality `g_j > c` is strict, so the threshold is not `1`. -/
theorem threshold_fails : threshold (1 / 2) (1 / 4) ≠ 1 := by
  rw [threshold_half le_rfl (by norm_num)]
  norm_num

theorem agreeProb_holds : agreeProb (1 / 2) 2 = 5 / 8 := by norm_num [agreeProb]

theorem agreeProb_fails : agreeProb (1 / 2) 2 ≠ 1 := by norm_num [agreeProb]

theorem halfAgree_holds : halfAgree (1 / 2) 2 = 5 / 16 := by norm_num [halfAgree, agreeProb]

theorem halfAgree_fails : halfAgree (1 / 2) 2 ≠ 5 / 8 := by norm_num [halfAgree, agreeProb]

theorem limitMoment_two : limitMoment (1 / 2) 2 = 4 / 3 := by
  rw [limitMoment_rec _ le_rfl, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, limitMoment_one, halfAgree, agreeProb]

theorem limitMoment_holds : limitMoment (1 / 2) 3 = 20 / 9 := by
  rw [limitMoment_rec _ (by norm_num), Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, limitMoment_one, limitMoment_two, halfAgree, agreeProb,
    Nat.choose]

theorem limitMoment_fails : limitMoment (1 / 2) 2 ≠ 1 := by
  rw [limitMoment_two]
  norm_num

/-- More than `r` steps give the same value. -/
theorem momentStep_holds : momentStep (1 / 2) 5 2 = 4 / 3 := by
  rw [momentStep_eq _ _ _ (by norm_num), limitMoment_two]

/-- With no steps the recursion has not started. -/
theorem momentStep_fails : momentStep (1 / 2) 0 2 ≠ 4 / 3 := by
  norm_num [momentStep]

theorem limitConst_holds : limitConst (1 / 2) (3 / 10) = 25 / 108 := by
  rw [limitConst, threshold_holds, agreeProb_holds, limitMoment_holds]
  norm_num [Nat.factorial]

theorem limitConst_fails : limitConst (1 / 2) (3 / 10) ≠ 25 / 18 := by
  rw [limitConst_holds]
  norm_num

/-- The limit of the best expected profit at `λ → 1` is `5 / 216`. -/
theorem critical_profit_example :
    1 * (edge (1 / 2) (threshold (1 / 2) (3 / 10)) - 3 / 10) * limitConst (1 / 2) (3 / 10) =
      5 / 216 := by
  rw [threshold_holds, edge_holds.2, limitConst_holds]
  norm_num

/-- `8 ^ (1 - 1 / 3) = 4`. -/
theorem profitScale_holds : profitScale (1 / 2) (3 / 10) 3 = 4 := by
  rw [profitScale, threshold_holds, ← Real.rpow_natCast 2 3, ← Real.rpow_mul (by norm_num),
    show ((3 : ℕ) : ℝ) * (1 - 1 / (((2 : ℕ) : ℝ) + 1)) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

theorem profitScale_fails : profitScale (1 / 2) (3 / 10) 3 ≠ 8 := by
  rw [profitScale_holds]
  norm_num

/-- At `n = s` the load is `1`. -/
theorem load_holds : load (1 / 2) (3 / 10) 3 4 = 1 := by
  rw [load, threshold_holds]
  norm_num

/-- The load is not `n / s`. -/
theorem load_fails : load (1 / 2) (3 / 10) 3 8 ≠ 2 := by
  rw [load, threshold_holds]
  norm_num

/-! ## The optimal rule -/

/-- The record `- - - -` with one initial sign and three ticks. -/
def allMinus : Record 1 3 := ![-1, -1, -1, -1]

/-- The record `+ + - +`: the word `+` is followed by `+` and `-`, and the word `-` by `+`. -/
def walk : Record 1 3 := ![1, 1, -1, 1]

/-- Only earlier ticks with the same context count. -/
theorem score_holds : score allMinus 0 = 0 ∧ score allMinus 2 = -2 ∧ score walk 1 = 1 ∧
    score walk 2 = 0 := by decide

theorem score_fails : score walk 2 ≠ 1 := by decide

/-- For `k = 2` the rule trades only after two equal ticks at the same context. -/
theorem bestRule_holds : bestRule (1 / 2) (3 / 10) allMinus 2 = -1 := by
  rw [bestRule, threshold_holds, score_holds.2.1]
  norm_num

theorem bestRule_fails : bestRule (1 / 2) (3 / 10) allMinus 1 ≠ -1 := by
  rw [bestRule, threshold_holds, show score allMinus 1 = -1 by decide]
  norm_num

theorem tradeCount_holds : tradeCount (1 / 2) (3 / 10) allMinus = 1 := by
  rw [tradeCount, Fin.sum_univ_three, bestRule_holds, bestRule, bestRule, threshold_holds,
    score_holds.1, show score allMinus 1 = -1 by decide]
  norm_num

theorem tradeCount_fails : tradeCount (1 / 2) (3 / 10) allMinus ≠ 3 := by
  rw [tradeCount_holds]
  norm_num

/-! ## The chain of contexts -/

theorem shift_holds : shift ![1, -1, -1] 1 = ![-1, -1, 1] := by decide

theorem shift_fails : shift ![1, -1, -1] 1 ≠ ![1, 1, -1] := by decide

theorem sum_sign (F : Sign → ℝ) : ∑ z : Sign, F z = F 1 + F (-1) := by
  rw [show (Finset.univ : Finset Sign) = {1, -1} by decide, Finset.sum_pair (by decide)]

theorem chain_holds : chain (1 / 2) (fun _ : Word 2 => 1) ![1, -1] ![-1, 1] = 3 / 4 := by
  rw [chain, Matrix.of_apply, sum_sign, ite_eq_left (by decide), ite_eq_right (by decide)]
  norm_num [signVal]

/-- A word cannot be followed by a word that does not overlap it. -/
theorem chain_fails : chain (1 / 2) (fun _ : Word 2 => 1) ![1, -1] ![1, 1] ≠ 3 / 4 := by
  rw [chain, Matrix.of_apply, sum_sign, ite_eq_right (by decide), ite_eq_right (by decide)]
  norm_num

theorem chain_plus (w : Word 1) : chain (1 / 2) (fun _ : Word 1 => 1) w ![1] = 3 / 4 := by
  have h1 : (![1] : Word 1) = shift w 1 := by revert w; decide
  have h2 : (![1] : Word 1) ≠ shift w (-1) := by revert w; decide
  rw [chain, Matrix.of_apply, sum_sign, ite_eq_left h1, ite_eq_right h2]
  norm_num [signVal]

/-- When every entry of the table is `+`, one step from a uniform word gives `+` the probability
`3 / 4`. -/
theorem wordLaw_holds : wordLaw (1 / 2) (fun _ : Word 1 => 1) 1 ![1] = 3 / 4 := by
  have h : chain (1 / 2) (fun _ : Word 1 => 1) ^ 1 = chain (1 / 2) fun _ : Word 1 => 1 :=
    pow_one _
  rw [wordLaw, h, Matrix.vecMul, dotProduct]
  simp only [chain_plus, Finset.sum_const, Finset.card_univ, Fintype.card_fun, sign_holds,
    Fintype.card_fin]
  norm_num

theorem wordLaw_zero {m : ℕ} (θ : ℝ) (H : Table m) (y : Word m) :
    wordLaw θ H 0 y = (1 / 2) ^ m := by
  rw [wordLaw, pow_zero, Matrix.vecMul_one]

theorem wordLaw_fails :
    wordLaw (1 / 2) (fun _ : Word 1 => 1) 1 ![1] ≠
      wordLaw (1 / 2) (fun _ : Word 1 => 1) 0 ![1] := by
  rw [wordLaw_holds, wordLaw_zero]
  norm_num

/-- For `m = 8` the chain makes one step, and for `m = 7` it makes none. -/
theorem shortLaw_holds (θ : ℝ) (H : Table 8) (H' : Table 7) :
    shortLaw θ H = wordLaw θ H 1 ∧ shortLaw θ H' = wordLaw θ H' 0 := ⟨rfl, rfl⟩

theorem shortLaw_fails : shortLaw (1 / 2) (fun _ : Word 1 => 1) ![1] ≠ 3 / 4 := by
  rw [shortLaw, show 1 / 8 = 0 from rfl, wordLaw_zero]
  norm_num

/-- The supremum in `hidden_chain_limits` is over a nonempty set that is bounded by `1`, for every
real `C`. -/
theorem late_error_bounded {m : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (C : ℝ) (r : ℕ)
    (y : Word m) :
    Nonempty (Word m × {t : ℕ // C * m ≤ t}) ∧
    ∀ i : Word m × {t : ℕ // C * m ≤ t},
      |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ r ≤ 1 := by
  constructor
  · obtain ⟨t, ht⟩ := exists_nat_ge (C * m)
    exact ⟨(y, ⟨t, ht⟩)⟩
  · intro i
    have a := chain_pow_mem h0 h1 H i.2 i.1 y
    have b := wordLaw_mem h0 h1 H (m / 8) y
    refine pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;> rw [shortLaw] <;>
      linarith [a.1, a.2, b.1, b.2]

/-! ## Witnesses for the hypotheses of the theorems -/

theorem model_spec_nonvacuous : ∃ (θ : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ (_ : ℕ), ∃ (_ : ℕ), True :=
  ⟨1 / 2, half_pos', half_lt_one', 1, 2, trivial⟩

theorem constants_spec_nonvacuous :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : c < θ, True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, trivial⟩

theorem predictable_gain_nonvacuous :
    ∃ (θ : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ (m : ℕ), ∃ (n : ℕ), ∃ (_ : Record m n), ∃ (_ : Fin n),
      True :=
  ⟨1 / 2, half_pos', half_lt_one', 1, 3, walk, 1, trivial⟩

/-- At time `1` of the record `+ + - +` the context `+` has come exactly once before, which is the
condition in part 2. -/
theorem predictable_gain_nonvacuous_second :
    ∃ (θ : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ (m : ℕ), ∃ (n : ℕ), ∃ (z : Record m n),
      ∃ (t : Fin n), ∃ _ : {i : Fin n | i < t ∧ context z i = context z t}.ncard = 1, True := by
  refine ⟨1 / 2, half_pos', half_lt_one', 1, 3, walk, 1, ?_, trivial⟩
  rw [show {i : Fin 3 | i < 1 ∧ context walk i = context walk 1} = {0} by
    ext i
    revert i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    decide]
  exact Set.ncard_singleton 0

theorem optimal_rule_nonvacuous :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, ∃ (_ : ℕ),
      ∃ (_ : ℕ), True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num, 0, 2, trivial⟩

/-- The conditions on the strategy in part 3, for the strategy `follow` and a one-point seed. -/
theorem optimal_rule_nonvacuous_strategy :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, ∃ (m : ℕ),
      ∃ (n : ℕ), ∃ (Ω : Type), ∃ (_ : MeasurableSpace Ω), ∃ (ρ : Measure Ω),
      ∃ (f : Ω → Record m n → Fin n → ℝ), ∃ _ : IsProbabilityMeasure ρ, ∃ _ : IsStrategy f,
        True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num, 0, 2, Unit, inferInstance,
    Measure.dirac (), fun _ x => follow x, inferInstance, isStrategy_follow, trivial⟩

/-! ### Sequences of record lengths

At `θ = 1/2` and `c = 3/10` we have `k = 2`, so `s = N ^ (2/3)`. -/

theorem scale_eq (m : ℕ) :
    profitScale (1 / 2) (3 / 10) m = (2 : ℝ) ^ ((m : ℝ) * (2 / 3)) := by
  rw [profitScale, threshold_holds, ← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem tendsto_scale : Tendsto (profitScale (1 / 2) (3 / 10)) atTop atTop := by
  simp only [funext scale_eq]
  exact tendsto_two_rpow (by norm_num)

/-- `n = 1` is far below both scales. -/
theorem tendsto_low :
    Tendsto (fun m : ℕ => ((1 : ℕ) : ℝ) / √((2 : ℝ) ^ m)) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ => ((1 : ℕ) : ℝ) / profitScale (1 / 2) (3 / 10) m) atTop (𝓝 0) := by
  constructor
  · simp only [sqrt_eq]
    exact tendsto_const_nhds.div_atTop (tendsto_two_rpow (by norm_num))
  · exact tendsto_const_nhds.div_atTop tendsto_scale

/-- `n = ⌊(κ s ^ 3) ^ (1/3)⌋` has `λ → κ`, for every `κ > 0`. -/
theorem tendsto_critical {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun m : ℕ => load (1 / 2) (3 / 10) m
      ⌊κ ^ (1 / 3 : ℝ) * profitScale (1 / 2) (3 / 10) m⌋₊) atTop (𝓝 κ) := by
  have hr : 0 < κ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hκ _
  have h : Tendsto (fun m : ℕ => (⌊κ ^ (1 / 3 : ℝ) * profitScale (1 / 2) (3 / 10) m⌋₊ : ℝ) /
      profitScale (1 / 2) (3 / 10) m) atTop (𝓝 (κ ^ (1 / 3 : ℝ))) := by
    refine tendsto_floor_ratio (tendsto_scale.const_mul_atTop hr) ?_ (one_mul_nhds _)
    refine tendsto_const_nhds.congr fun m => ?_
    rw [mul_div_cancel_right₀ _ (profitScale_pos _ _ m).ne']
  have h3 := h.pow 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le,
    show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  refine h3.congr fun m => ?_
  rw [load_eq, threshold_holds]

/-- `n = 2 ^ m` is far above both scales. -/
theorem tendsto_high :
    Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ) / √((2 : ℝ) ^ m)) atTop atTop ∧
    Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ) / profitScale (1 / 2) (3 / 10) m) atTop atTop := by
  have e : ∀ (m : ℕ) (a : ℝ), ((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ ((m : ℝ) * a) =
      (2 : ℝ) ^ ((m : ℝ) * (1 - a)) := fun m a => by
    rw [mul_sub, mul_one, Real.rpow_sub (by norm_num), Real.rpow_natCast]
    push_cast
    rfl
  constructor
  · simp only [sqrt_eq, e]
    exact tendsto_two_rpow (by norm_num)
  · simp only [scale_eq, e]
    exact tendsto_two_rpow (by norm_num)

/-- `n = ⌊N ^ (7/12)⌋` lies between the two scales `N ^ (1/2)` and `N ^ (2/3)`. -/
theorem tendsto_between :
    Tendsto (fun m : ℕ => (⌊(2 : ℝ) ^ ((m : ℝ) * (7 / 12))⌋₊ : ℝ) / √((2 : ℝ) ^ m))
      atTop atTop ∧
    Tendsto (fun m : ℕ => (⌊(2 : ℝ) ^ ((m : ℝ) * (7 / 12))⌋₊ : ℝ) /
      profitScale (1 / 2) (3 / 10) m) atTop (𝓝 0) := by
  have hf := tendsto_two_rpow (a := 7 / 12) (by norm_num)
  constructor
  · refine tendsto_floor_ratio hf ?_ one_mul_atTop
    simp only [sqrt_eq, ← Real.rpow_sub two_pos, ← mul_sub]
    exact tendsto_two_rpow (by norm_num)
  · refine tendsto_floor_ratio hf ?_ (one_mul_nhds 0)
    have h : ∀ m : ℕ, (2 : ℝ) ^ ((m : ℝ) * (7 / 12)) / profitScale (1 / 2) (3 / 10) m =
        ((2 : ℝ) ^ ((m : ℝ) * (1 / 12)))⁻¹ := fun m => by
      rw [scale_eq, ← Real.rpow_sub two_pos, ← Real.rpow_neg two_pos.le]
      congr 1
      ring
    simp only [h]
    exact (tendsto_two_rpow (by norm_num)).inv_tendsto_atTop

theorem uniform_trades_and_value_nonvacuous :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num, trivial⟩

/-- Part 3 of `uniform_trades_and_value`: `n = ⌊m s⌋` has `n ≤ m s` and `λ → ∞`. -/
theorem uniform_trades_and_value_nonvacuous_growing :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, ∃ (n : ℕ → ℕ),
      ∃ _ : ∀ᶠ m : ℕ in atTop, (n m : ℝ) ≤ m * profitScale θ c m,
      ∃ _ : Tendsto (fun m => load θ c m (n m)) atTop atTop, ∃ (ε : ℝ), ∃ _ : 0 < ε, True := by
  refine ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num,
    fun m => ⌊(m : ℝ) * profitScale (1 / 2) (3 / 10) m⌋₊, Eventually.of_forall fun m =>
      Nat.floor_le (mul_nonneg m.cast_nonneg (profitScale_pos _ _ m).le), ?_, 1, one_pos, trivial⟩
  have hf : Tendsto (fun m : ℕ => (m : ℝ) * profitScale (1 / 2) (3 / 10) m) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_scale
  have h : Tendsto (fun m : ℕ => (⌊(m : ℝ) * profitScale (1 / 2) (3 / 10) m⌋₊ : ℝ) /
      profitScale (1 / 2) (3 / 10) m) atTop atTop := by
    refine tendsto_floor_ratio hf ?_ one_mul_atTop
    refine tendsto_natCast_atTop_atTop.congr fun m => ?_
    rw [mul_div_cancel_right₀ _ (profitScale_pos _ _ m).ne']
  refine ((tendsto_pow_atTop (n := 3) (by norm_num)).comp h).congr fun m => ?_
  rw [load_eq, threshold_holds]
  rfl

theorem detectable_but_untradable_nonvacuous :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num, trivial⟩

/-- Parts 2 and 3 of `detectable_but_untradable`: `n / √N → 0` and `n / s → 0`. -/
theorem detectable_but_untradable_nonvacuous_low :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, ∃ (n : ℕ → ℕ),
      ∃ _ : Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop (𝓝 0),
      ∃ _ : Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0), True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num, fun _ => 1, tendsto_low.1,
    tendsto_low.2, trivial⟩

/-- Part 4 of `detectable_but_untradable`: `λ → κ`. The sequence in the proof works for every
`κ > 0`. -/
theorem detectable_but_untradable_nonvacuous_critical :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ,
      ∀ κ : ℝ, 0 < κ → ∃ n : ℕ → ℕ, Tendsto (fun m => load θ c m (n m)) atTop (𝓝 κ) :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num,
    fun _ hκ => ⟨_, tendsto_critical hκ⟩⟩

/-- Parts 1 and 5 of `detectable_but_untradable`: `n / √N → ∞` and `n / s → ∞`. -/
theorem detectable_but_untradable_nonvacuous_high :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, ∃ (n : ℕ → ℕ),
      ∃ _ : Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop,
      ∃ _ : Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop atTop, True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num, fun m => 2 ^ m,
    tendsto_high.1, tendsto_high.2, trivial⟩

/-- Parts 6 and 7 of `detectable_but_untradable`: `n / √N → ∞` and `n / s → 0` with
`c ≥ θ ^ 2`. -/
theorem detectable_but_untradable_nonvacuous_between :
    ∃ (θ : ℝ), ∃ (c : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ _ : 0 ≤ c, ∃ _ : c < θ, ∃ (n : ℕ → ℕ),
      ∃ _ : Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop,
      ∃ _ : Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0),
      ∃ _ : θ ^ 2 ≤ c, True :=
  ⟨1 / 2, 3 / 10, half_pos', half_lt_one', by norm_num, by norm_num, _, tendsto_between.1,
    tendsto_between.2, by norm_num, trivial⟩

theorem hidden_chain_limits_nonvacuous : ∃ (θ : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, True :=
  ⟨1 / 2, half_pos', half_lt_one', trivial⟩

/-- The exponent `r` of both parts. -/
theorem hidden_chain_limits_nonvacuous_exponent :
    ∃ (θ : ℝ), ∃ _ : 0 < θ, ∃ _ : θ < 1, ∃ (r : ℕ), ∃ _ : 1 ≤ r, True :=
  ⟨1 / 2, half_pos', half_lt_one', 1, le_rfl, trivial⟩

end DetectionPrecedesProfit.Sanity
