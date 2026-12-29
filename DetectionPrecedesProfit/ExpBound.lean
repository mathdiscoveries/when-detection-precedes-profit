/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Counts
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential bound for the realized profit

The realized net profit of the rule `f*` differs from its predictable part by a sum of centered
terms, one for each trade. This file proves the exponential inequality for such sums, under both
laws of the record. Under the hidden-table law a profit of at most `(g_k - c) / 2` per trade is
unlikely when there are many trades. Under the fair law, for the rule without costs, a profit of at
least a fixed positive amount per trade is unlikely when there are many trades.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open MeasureTheory ProbabilityTheory

variable {m n : ℕ} {θ : ℝ}

/-- **Hoeffding's lemma for a sign of mean `e`.** -/
theorem hoeffding_sign {e : ℝ} (he : |e| ≤ 1) (u : ℝ) :
    (1 + e) / 2 * Real.exp (u * (1 - e)) + (1 - e) / 2 * Real.exp (u * (-1 - e)) ≤
      Real.exp (u ^ 2 / 2) := by
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have hp : 0 ≤ (1 + e) / 2 := by linarith
  have hq : 0 ≤ (1 - e) / 2 := by linarith
  set μ : Measure ℝ := ENNReal.ofReal ((1 + e) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - e) / 2) • Measure.dirac (-1) with hμ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [hμ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp hq, show (1 + e) / 2 + (1 - e) / 2 = 1 by ring, ENNReal.ofReal_one]⟩
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = (1 + e) / 2 * f 1 + (1 - e) / 2 * f (-1) := by
    intro f
    rw [hμ, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
  have hb : ∀ᵐ x ∂μ, id x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hμ, ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;> rw [ae_dirac_eq] <;> simp
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := id) aemeasurable_id hb).mgf_le u
  have hm : ∫ x, id x ∂μ = e := by rw [hint]; simp only [id]; ring
  rw [mgf, hm, hint] at h
  simp only [id] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
    have : ‖(1 : ℝ) - -1‖₊ = 2 := by
      ext; simp only [coe_nnnorm, Real.norm_eq_abs]; norm_num
    rw [this]; norm_num
  rw [this]; norm_num

theorem mean_sum {ι : Type*} (P : Record m n → ℝ) (I : Finset ι) (F : ι → Record m n → ℝ) :
    mean P (fun x => ∑ i ∈ I, F i x) = ∑ i ∈ I, mean P (F i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem signVal_eq (s : Sign) : signVal s = 1 ∨ signVal s = -1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · left; simp [signVal]
  · right; simp [signVal]

/-- The exponent of the inequality, up to the time `j`. -/
noncomputable def expo (v : ℝ) (f e : Record m n → Fin n → ℝ) (x : Record m n) (j : ℕ) : ℝ :=
  ∑ t : Fin n with t.val < j, (v * (f x t * (signVal (tick x t) - e x t)) - v ^ 2 / 2 * |f x t|)

/-- **The exponential inequality.** `P` is a probability distribution on records. The positions
`f x t` and the numbers `e x t` depend only on the signs before the tick at time `t`. The positions are
`-1`, `0` or `1`. The numbers `e x t` have absolute value at most `1` and are the conditional means of
the tick given the signs before it. -/
theorem mean_exp_le {P : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    {f e : Record m n → Fin n → ℝ} (hf : ∀ x y t, AgreeBefore t x y → f x t = f y t)
    (he : ∀ x y t, AgreeBefore t x y → e x t = e y t) (he1 : ∀ x t, |e x t| ≤ 1)
    (hf1 : ∀ x t, f x t ^ 2 = |f x t|)
    (hmean : ∀ (t : Fin n) (F : Record m n → ℝ), (∀ x y, AgreeBefore t x y → F x = F y) →
      mean P (fun x => F x * signVal (tick x t)) = mean P fun x => F x * e x t) (v : ℝ) :
    mean P (fun x => Real.exp (v * ∑ t, f x t * (signVal (tick x t) - e x t) -
      v ^ 2 / 2 * ∑ t, |f x t|)) ≤ 1 := by
  have key : ∀ j ≤ n, mean P (fun x => Real.exp (expo v f e x j)) ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [expo, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Real.exp_zero]
      rw [mean_const_one, hP1]
    | succ j ih =>
      intro hj
      refine le_trans ?_ (ih (by omega))
      set t : Fin n := ⟨j, hj⟩ with ht
      have hsplit : ∀ x : Record m n, expo v f e x (j + 1) = expo v f e x j +
          (v * (f x t * (signVal (tick x t) - e x t)) - v ^ 2 / 2 * |f x t|) := by
        intro x
        have : (Finset.univ.filter fun i : Fin n => i.val < j + 1) =
            insert t (Finset.univ.filter fun i : Fin n => i.val < j) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ht]
          omega
        rw [expo, this, Finset.sum_insert (by simp [ht]), expo, add_comm]
      have hagree : ∀ x y : Record m n, AgreeBefore t x y → expo v f e x j = expo v f e y j := by
        intro x y h
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi : i.val < j := (Finset.mem_filter.1 hi).2
        have h' : AgreeBefore i x y := fun a ha => h a (by simp only [ht]; omega)
        rw [hf x y i h', he x y i h', tick, tick, h (Fin.natAdd m i) (by simp [ht, hi])]
      set u : Record m n → ℝ := fun x => v * f x t with hu
      set E : Record m n → ℝ := fun x => Real.exp (expo v f e x j) * Real.exp (-(v ^ 2 / 2 * |f x t|))
        with hE
      have hE0 : ∀ x, 0 ≤ E x := fun x => by positivity
      set F₀ : Record m n → ℝ := fun x =>
        E x * ((Real.exp (u x * (1 - e x t)) + Real.exp (u x * (-1 - e x t))) / 2) with hF₀
      set F₁ : Record m n → ℝ := fun x =>
        E x * ((Real.exp (u x * (1 - e x t)) - Real.exp (u x * (-1 - e x t))) / 2) with hF₁
      have hF₁' : ∀ x y, AgreeBefore t x y → F₁ x = F₁ y := fun x y h => by
        simp only [hF₁, hE, hu]
        rw [hagree x y h, hf x y t h, he x y t h]
      have e1 : ∀ x, Real.exp (expo v f e x (j + 1)) = F₀ x + F₁ x * signVal (tick x t) := by
        intro x
        rw [hsplit, sub_eq_add_neg, ← add_assoc, Real.exp_add, Real.exp_add]
        simp only [hF₀, hF₁, hE, hu]
        rcases signVal_eq (tick x t) with h | h
        · rw [h, ← mul_assoc v]; ring
        · rw [h, ← mul_assoc v]; ring
      have e2 : mean P (fun x => Real.exp (expo v f e x (j + 1))) =
          mean P fun x => F₀ x + F₁ x * e x t := by
        rw [mean_add, ← hmean t F₁ hF₁', ← mean_add]
        exact Finset.sum_congr rfl fun x _ => congrArg (P x * ·) (e1 x)
      rw [e2]
      refine mean_mono hP fun x => ?_
      have h := hoeffding_sign (he1 x t) (u x)
      have hu2 : u x ^ 2 / 2 = v ^ 2 / 2 * |f x t| := by rw [hu, mul_pow, hf1]; ring
      calc F₀ x + F₁ x * e x t = E x * ((1 + e x t) / 2 * Real.exp (u x * (1 - e x t)) +
            (1 - e x t) / 2 * Real.exp (u x * (-1 - e x t))) := by simp only [hF₀, hF₁]; ring
        _ ≤ E x * Real.exp (v ^ 2 / 2 * |f x t|) := by
            rw [← hu2]; exact mul_le_mul_of_nonneg_left h (hE0 x)
        _ = Real.exp (expo v f e x j) := by
            simp only [hE]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine le_trans (le_of_eq ?_) (key n le_rfl)
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [expo]
  rw [this, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]

/-- A Chernoff bound. -/
theorem prob_le_of_exp {P : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) {Z : Record m n → ℝ}
    (hZ : mean P (fun x => Real.exp (Z x)) ≤ 1) {A : Set (Record m n)} {b : ℝ}
    (hA : ∀ x ∈ A, b ≤ Z x) : prob P A ≤ Real.exp (-b) := by
  rw [prob_eq_mean]
  calc _ ≤ mean P fun x => Real.exp (-b) * Real.exp (Z x) := by
        refine mean_mono hP fun x => ?_
        by_cases hx : x ∈ A
        · rw [ind_true hx, ← Real.exp_add]
          exact Real.one_le_exp (by linarith [hA x hx])
        · rw [ind_false hx]; positivity
    _ ≤ _ := by
        rw [mean_mul_left]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hZ

/-! ## The rule `f*` -/

theorem pos_sq (θ c : ℝ) (S : ℤ) : pos θ c S ^ 2 = |pos θ c S| := by
  unfold pos
  split_ifs
  · rcases lt_trichotomy S 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · rw [h]; norm_num
    · rw [Int.sign_eq_one_of_pos h]; norm_num
  · norm_num

theorem abs_tickMean_le (h0 : 0 < θ) (h1 : θ < 1) (S : ℤ) : |tickMean θ S| ≤ 1 := by
  rw [abs_tickMean h0]
  linarith [edge_lt h0 S.natAbs]

/-- The predictable part of the net profit of `f*`. -/
noncomputable def drift (θ c : ℝ) (x : Record m n) : ℝ := ∑ t, gain θ c (score x t)

theorem netProfit_sub_drift {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ)
    (x : Record m n) : netProfit c (bestRule θ c) x - drift θ c x =
      ∑ t, bestRule θ c x t * (signVal (tick x t) - tickMean θ (score x t)) := by
  rw [netProfit, drift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← pos_gain h0 h1 hc0 hc, bestRule_eq]; ring

/-- The exponential inequality for `f*` under the hidden-table law. -/
theorem mean_exp_hidden {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) (v : ℝ) :
    mean (hiddenProb θ m n) (fun x => Real.exp (v * (netProfit c (bestRule θ c) x - drift θ c x) -
      v ^ 2 / 2 * tradeCount θ c x)) ≤ 1 := by
  have h := mean_exp_le (hiddenProb_nonneg h0 h1) sum_hiddenProb (f := bestRule θ c)
    (e := fun (x : Record m n) t => tickMean θ (score x t))
    (fun x y t h => bestRule_predictable c h) (fun x y t h => by rw [h.score])
    (fun x t => abs_tickMean_le h0 h1 _) (fun x t => pos_sq θ c _)
    (fun t F hF => mean_mul_tick h0 h1 t hF) v
  simp only [← netProfit_sub_drift h0 h1 hc0 hc] at h
  exact h

theorem drift_ge {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) (x : Record m n) :
    (edge θ (threshold θ c) - c) * tradeCount θ c x ≤ drift θ c x := by
  rw [tradeCount, drift, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [bestRule_eq, abs_pos_eq h0 h1 hc]
  by_cases h : (threshold θ c : ℤ) ≤ |score x t|
  · rw [ind_true h, mul_one]; exact gain_ge h0 h
  · rw [ind_false h, mul_zero]; exact gain_nonneg _

/-- **Many trades give a profit.** -/
theorem prob_low_profit {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) (J : ℝ) :
    prob (hiddenProb θ m n) {x | netProfit c (bestRule θ c) x ≤
      (edge θ (threshold θ c) - c) / 2 * tradeCount θ c x ∧ J ≤ tradeCount θ c x} ≤
      Real.exp (-(((edge θ (threshold θ c) - c) / 2) ^ 2 / 2 * J)) := by
  set a := (edge θ (threshold θ c) - c) / 2 with ha
  have ha0 : 0 < a := by have := edge_threshold h0 h1 hc; positivity
  refine prob_le_of_exp (hiddenProb_nonneg h0 h1) (mean_exp_hidden h0 h1 hc0 hc (-a)) ?_
  rintro x ⟨hx1, hx2⟩
  have hd := drift_ge h0 h1 hc x
  rw [show edge θ (threshold θ c) - c = 2 * a by rw [ha]; ring] at hd
  have h2 : a * tradeCount θ c x ≤ drift θ c x - netProfit c (bestRule θ c) x := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 ha0.le
  have h4 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ a ^ 2 / 2)
  nlinarith

/-! ## The fair law -/

/-- Under the fair law a tick is centered given the signs before it. -/
theorem mean_fair_tick (t : Fin n) {F : Record m n → ℝ}
    (hF : ∀ x y, AgreeBefore t x y → F x = F y) :
    mean (fairProb m n) (fun x => F x * signVal (tick x t)) = 0 := by
  set i : Fin (m + n) := Fin.natAdd m t with hi
  set φ : Record m n → Record m n := fun x => Function.update x i (-x i) with hφ
  have hφ2 : Function.Involutive φ := fun x => by
    funext a
    by_cases h : a = i
    · subst h; simp [hφ]
    · simp [hφ, h]
  have h1 : ∀ x, F (φ x) = F x := fun x => hF _ _ fun a ha => by
    have : a ≠ i := fun h => by rw [h, hi] at ha; simp at ha
    simp [hφ, this]
  have h2 : ∀ x, signVal (tick (φ x) t) = -signVal (tick x t) := fun x => by
    simp only [tick, hφ, ← hi, Function.update_self, signVal]
    push_cast; rfl
  have h : mean (fairProb m n) (fun x => F x * signVal (tick x t)) =
      -mean (fairProb m n) fun x => F x * signVal (tick x t) := by
    conv_lhs => rw [mean, ← Equiv.sum_comp (hφ2.toPerm φ)]
    rw [mean, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change fairProb m n (φ x) * (F (φ x) * signVal (tick (φ x) t)) = _
    rw [h1, h2]; simp only [fairProb]; ring
  linarith

/-- **The rule without costs under the fair law.** It bounds the first error of the test in Section 7. -/
theorem prob_fair_profit (a J : ℝ) (ha : 0 ≤ a) :
    prob (fairProb m n) {x | J ≤ tradeCount θ 0 x ∧
      a * tradeCount θ 0 x ≤ netProfit 0 (bestRule θ 0) x} ≤ Real.exp (-(a ^ 2 / 2 * J)) := by
  have h := mean_exp_le (P := fairProb m n) fairProb_nonneg sum_fairProb (f := bestRule θ 0)
    (e := fun _ _ => 0) (fun x y t h => bestRule_predictable 0 h) (fun _ _ _ _ => rfl)
    (fun _ _ => by simp) (fun x t => pos_sq θ 0 _)
    (fun t F hF => by rw [mean_fair_tick t hF]; simp [mean]) a
  refine prob_le_of_exp fairProb_nonneg h ?_
  rintro x ⟨hx1, hx2⟩
  have e : ∑ t, bestRule θ 0 x t * (signVal (tick x t) - 0) = netProfit 0 (bestRule θ 0) x := by
    rw [netProfit]; exact Finset.sum_congr rfl fun t _ => by ring
  have e2 : ∑ t, |bestRule θ 0 x t| = tradeCount θ 0 x := rfl
  rw [e, e2]
  have h3 := mul_le_mul_of_nonneg_left hx2 ha
  have h4 := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ a ^ 2 / 2)
  nlinarith

end DetectionPrecedesProfit
