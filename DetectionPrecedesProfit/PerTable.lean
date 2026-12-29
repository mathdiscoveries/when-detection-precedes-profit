/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Mixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The counts on every table

For each table this file bounds the errors in the mean of the marked count `YY` and in the mean of the
count `CC` of longer tuples, for all record lengths `n` up to a given size `X` at once. It also
bounds the mean absolute deviation of `YY`, where the bound contains `√λ`. There are three kinds of
tables: the well-mixed ones, the ones with small probabilities that do not mix, and the rest. The
last two are rare, and cruder bounds are enough for them.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Finset (range)

variable {m : ℕ} {θ : ℝ}

theorem abs_le_sq_div_add {a : ℝ} (ha : 0 < a) (z : ℝ) : |z| ≤ z ^ 2 / a + a := by
  rcases le_total |z| a with h | h
  · have : 0 ≤ z ^ 2 / a := by positivity
    linarith
  · have h2 : |z| ≤ z ^ 2 / a := by
      rw [le_div_iff₀ ha, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg z)
    linarith

theorem div_one_add_sqrt_le {l : ℝ} (hl : 0 ≤ l) : l / (1 + √l) ≤ √l := by
  have h := Real.sqrt_nonneg l
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.mul_self_sqrt hl]

theorem errB_nonneg (_h0 : 0 < θ) (h1 : θ < 1) (m T k : ℕ) {U η ρ : ℝ} (hU : 0 ≤ U) (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ) : 0 ≤ errB θ m T k U η ρ := by
  have := one_sub_qq_pos h1
  unfold errB; positivity

/-- The mean number of short returns of the table `H`, up to a constant factor. -/
noncomputable def retS (θ : ℝ) (H : Table m) (T : ℕ) : ℝ := ∑ y, ret θ H T y / (1 - qq θ)

theorem retS_nonneg (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (T : ℕ) : 0 ≤ retS θ H T :=
  Finset.sum_nonneg fun y _ => div_nonneg (ret_nonneg h0 h1 H T y) (one_sub_qq_pos h1).le

/-- The error in the lower bound for the windows. -/
noncomputable def err₁ (k m W : ℕ) (X D : ℝ) : ℝ :=
  2 ^ m * 2 * X ^ (k + 2) * (X * (2 ^ m * D) * (W : ℝ) ^ (k + 2))

/-- The errors in the variance bound that tend to `0`. -/
noncomputable def err₂ (k m W : ℕ) (X D η : ℝ) : ℝ :=
  4 * (2 ^ (k + 2) * (X * (W : ℝ) ^ (k + 2) * η ^ (k + 2))) +
    3 * (2 ^ m * 2 * X ^ (k + 2)) ^ 2 * (X * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 2)))

/-- The constant in the variance bound. -/
noncomputable def varC (θ : ℝ) (k : ℕ) : ℝ := 4 * (2 ^ (k + 3) * greenC θ k)

theorem varC_nonneg (h1 : θ < 1) (k : ℕ) : 0 ≤ varC θ k := by
  have := one_sub_qq_pos h1
  unfold varC greenC; positivity

/-- The error in the mean of the marked count, for a table that is well-mixed. -/
noncomputable def goodE (θ : ℝ) (k m T W : ℕ) (X U D η Lb Δ ρ : ℝ) : ℝ :=
  bet θ k * (Lb * Δ + lossB k T W Lb (X * (1 / 2) ^ m) * limitMoment θ (k + 2)) +
    2 * errB θ m T k U η ρ + err₁ k m W X D

/-- The error in the mean of the marked count, for a table that is not well-mixed. -/
noncomputable def badE (θ : ℝ) (k m : ℕ) (X U Lb : ℝ) (P Q : Prop) : ℝ :=
  ind Q * (bet θ k * Lb * ((2 ^ m * U) ^ (k + 2) + limitMoment θ (k + 2))) +
    ind (¬P) * (2 * X ^ (k + 2) + bet θ k * Lb * limitMoment θ (k + 2))

section fixed

variable (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) {T W n k : ℕ} {X U D η Lb Δ : ℝ}
  (hnX : (n : ℝ) ≤ X) (hlL : ldk k m n ≤ Lb) (hη : X * (U + D) ≤ η) (hη1 : η ≤ 1)
  (hW : 1 ≤ W) (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1) (hD : 0 ≤ D) (hU : 0 ≤ U) (hΔ : 0 ≤ Δ)
include h0 h1 hnX hlL hη hD hU hΔ

omit hlL hη hD hU hΔ h0 h1 in
theorem X_nonneg : 0 ≤ X := (Nat.cast_nonneg n).trans hnX

omit hlL hΔ h0 h1 in
theorem n_small : (n : ℝ) * (U + D) ≤ η :=
  (mul_le_mul_of_nonneg_right hnX (add_nonneg hU hD)).trans hη

omit hlL hΔ h0 h1 in
theorem eta_nonneg : 0 ≤ η :=
  (mul_nonneg (Nat.cast_nonneg n) (add_nonneg hU hD)).trans (n_small hnX hη hD hU)

omit hη hD hU in
theorem goodMain_le :
    bet θ k * (ldk k m n * Δ + lossB k T W (ldk k m n) (n * (1 / 2) ^ m) * limitMoment θ (k + 2)) ≤
      bet θ k * (Lb * Δ + lossB k T W Lb (X * (1 / 2) ^ m) * limitMoment θ (k + 2)) := by
  have hM := (limitMoment_pos h0 h1 (k + 2)).le
  have hβ := (bet_pos h0 h1 k).le
  have hl := ldk_nonneg k m n
  unfold lossB
  gcongr

/-- **A well-mixed table.** The mean of the marked count, and its mean absolute deviation. -/
theorem good_table (hM : Mixed θ H T U D) (hη1 : η ≤ 1) (hW : 1 ≤ W)
    (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1)
    (hhi : powMean (hiE θ H T D) (k + 2) ≤ limitMoment θ (k + 2) + Δ)
    (hlo : limitMoment θ (k + 2) - Δ ≤ powMean (loE θ H T D) (k + 2)) :
    |EW θ H (unif m) n (YY m (k + 1) n) - bet θ k * limitMoment θ (k + 2) * ldk k m n| ≤
        goodE θ k m T W X U D η Lb Δ (retS θ H T) ∧
    (EW θ H (unif m) n fun s =>
        |YY m (k + 1) n s - bet θ k * limitMoment θ (k + 2) * ldk k m n|) ≤
      3 * goodE θ k m T W X U D η Lb Δ (retS θ H T) + err₂ k m W X D η +
        varC θ k * (Lb * Δ) + (1 + varC θ k * limitMoment θ (k + 2)) * (1 + √(ldk k m n)) := by
  set M := limitMoment θ (k + 2) with hMdef
  have hM0 : 0 ≤ M := (limitMoment_pos h0 h1 (k + 2)).le
  have hβ := (bet_pos h0 h1 k).le
  have hl := ldk_nonneg k m n
  have hX := X_nonneg hnX
  have hns := n_small hnX hη hD hU
  have hη0 := eta_nonneg hnX hη hD hU
  have hL := hM.longBd h0 h1 hns
  set K := n / (T + W) with hK
  have hKn : K * (T + W) ≤ n := Nat.div_mul_le_self n (T + W)
  have hKn' : K ≤ n := Nat.div_le_self n (T + W)
  have hKX : (K : ℝ) ≤ X := le_trans (by exact_mod_cast hKn') hnX
  have near := hM.near T le_rfl
  have hgood := goodMain_le (W := W) (T := T) h0 h1 hnX hlL hΔ
  have main := hM.eH_near h0 h1 hW hns hM0 hΔ hhi hlo
  have up := hM.YY_le h0 h1 hns hhi
  have lo := EW_YP_ge h0 h1 H T W hD near hKn hW (k + 1)
  have var := YP_var h0 h1 H hL hη1 hW hWm hD near hKn k
  have hE1 : 2 ^ m * 2 * (K.choose (k + 1 + 1) : ℝ) * (K * (2 ^ m * D) * (W : ℝ) ^ (k + 1 + 1)) ≤
      err₁ k m W X D := by
    have : (K.choose (k + 1 + 1) : ℝ) ≤ X ^ (k + 2) :=
      (choose_cast_le_pow hKn').trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnX _)
    unfold err₁
    gcongr
  have hYP : EW θ H (unif m) n (YP m T W K (k + 1)) ≤ EW θ H (unif m) n (YY m (k + 1) n) :=
    EW_mono H _ h0 h1 unif_nonneg fun s => YP_le_YY hKn (k + 1) s
  set e := eH θ H T W K (k + 1) with he
  set E := EW θ H (unif m) n (YY m (k + 1) n) with hE
  set E' := EW θ H (unif m) n (YP m T W K (k + 1)) with hE'
  set b := bet θ k * M * ldk k m n with hb
  set A := bet θ k * (Lb * Δ + lossB k T W Lb (X * (1 / 2) ^ m) * M) with hA
  set r := errB θ m T k U η (retS θ H T) with hr
  have hr0 : 0 ≤ r := errB_nonneg h0 h1 m T k hU hη0 (retS_nonneg h0 h1 H T)
  have hβΔ : bet θ k * (ldk k m n * Δ) ≤ A := by
    refine le_trans ?_ hgood
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hβ
    unfold lossB; positivity
  have hG : goodE θ k m T W X U D η Lb Δ (retS θ H T) = A + 2 * r + err₁ k m W X D := rfl
  have up' : E ≤ b + A + 2 * r := up.trans (by
    have : errB θ m T k U η (∑ y, ret θ H T y / (1 - qq θ)) = r := rfl
    linarith)
  have main' := main.trans hgood
  have m1 := abs_le.1 main'
  have hA0 : 0 ≤ A := (abs_nonneg _).trans main'
  have hE10 : 0 ≤ err₁ k m W X D := by unfold err₁; positivity
  constructor
  · rw [hG, abs_le]
    constructor <;> linarith
  · set a := 1 + √(ldk k m n) with ha
    have ha1 : 1 ≤ a := by have := Real.sqrt_nonneg (ldk k m n); linarith
    have ha0 : 0 < a := by linarith
    have pt : ∀ s, |YY m (k + 1) n s - b| ≤ YY m (k + 1) n s - YP m T W K (k + 1) s +
        a⁻¹ * (YP m T W K (k + 1) s - e) ^ 2 + (a + A) * 1 := by
      intro s
      have p1 := YP_le_YY (m := m) hKn (k + 1) s
      have p2 := abs_le_sq_div_add ha0 (YP m T W K (k + 1) s - e)
      have p3 : |YY m (k + 1) n s - b| ≤ |YY m (k + 1) n s - YP m T W K (k + 1) s| +
          |YP m T W K (k + 1) s - e| + |e - b| := by
        have := abs_add_three (YY m (k + 1) n s - YP m T W K (k + 1) s) (YP m T W K (k + 1) s - e)
          (e - b)
        rwa [show YY m (k + 1) n s - YP m T W K (k + 1) s + (YP m T W K (k + 1) s - e) + (e - b) =
          YY m (k + 1) n s - b by ring] at this
      rw [abs_of_nonneg (by linarith : 0 ≤ YY m (k + 1) n s - YP m T W K (k + 1) s)] at p3
      rw [div_eq_inv_mul] at p2
      linarith
    have h2 := EW_mono (n := n) H (unif m) h0 h1 unif_nonneg pt
    rw [EW_add, EW_add, EW_sub, EW_mul_left, EW_mul_left, EW_one, sum_unif, mul_one] at h2
    set V := EW θ H (unif m) n fun s => (YP m T W K (k + 1) s - e) ^ 2 with hV
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hgC := varC_nonneg h1 k
    have var' : V ≤ err₂ k m W X D η + varC θ k * (ldk k m n * (M + Δ)) := by
      refine var.trans ?_
      rw [mul_sum_pow_eq]
      have t1 : n * (W : ℝ) ^ (k + 2) * η ^ (k + 2) ≤ X * (W : ℝ) ^ (k + 2) * η ^ (k + 2) := by
        gcongr
      have t2 : 3 * (2 ^ m * 2 * (n : ℝ) ^ (k + 2)) ^ 2 *
          (n * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 2))) ≤
          3 * (2 ^ m * 2 * X ^ (k + 2)) ^ 2 * (X * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 2))) := by
        gcongr
      have t3 : varC θ k * (ldk k m n * powMean (hiE θ H T D) (k + 2)) ≤
          varC θ k * (ldk k m n * (M + Δ)) := by gcongr
      have t4 : (2 : ℝ) ^ (k + 2) * (n * (W : ℝ) ^ (k + 2) * η ^ (k + 2)) ≤
          2 ^ (k + 2) * (X * (W : ℝ) ^ (k + 2) * η ^ (k + 2)) := by gcongr
      unfold err₂
      have : varC θ k * (ldk k m n * powMean (hiE θ H T D) (k + 2)) =
        4 * (2 ^ (k + 3) * greenC θ k * (ldk k m n * powMean (hiE θ H T D) (k + 2))) := by
        rw [varC]; ring
      linarith
    have hE2 : 0 ≤ err₂ k m W X D η := by unfold err₂; positivity
    have hia : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
    have hia0 : 0 ≤ a⁻¹ := by positivity
    have q1 : a⁻¹ * err₂ k m W X D η ≤ err₂ k m W X D η := mul_le_of_le_one_left hE2 hia
    have q2 : a⁻¹ * ldk k m n ≤ √(ldk k m n) := by
      rw [← div_eq_inv_mul]; exact div_one_add_sqrt_le hl
    have q3 : a⁻¹ * (ldk k m n * Δ) ≤ Lb * Δ := by
      calc _ ≤ 1 * (Lb * Δ) := by gcongr
        _ = _ := one_mul _
    have q4 : a⁻¹ * V ≤ err₂ k m W X D η + varC θ k * M * √(ldk k m n) +
        varC θ k * (Lb * Δ) := by
      calc _ ≤ a⁻¹ * (err₂ k m W X D η + varC θ k * (ldk k m n * (M + Δ))) := by gcongr
        _ = a⁻¹ * err₂ k m W X D η + varC θ k * M * (a⁻¹ * ldk k m n) +
            varC θ k * (a⁻¹ * (ldk k m n * Δ)) := by ring
        _ ≤ _ := by gcongr
    have q5 : 0 ≤ varC θ k * M := by positivity
    rw [hG]
    have : (1 + varC θ k * M) * a = a + varC θ k * M + varC θ k * M * √(ldk k m n) := by
      rw [ha]; ring
    linarith

omit hlL hΔ hW hWm hη1 in
/-- A table with small probabilities. -/
theorem flat_YY_le (hl : ∀ t, T ≤ t → ∀ x y, (chain θ H ^ t) x y ≤ U)
    (hu : ∀ t y, wordLaw θ H t y ≤ U) :
    EW θ H (unif m) n (YY m (k + 1) n) ≤ bet θ k * ldk k m n * (2 ^ m * U) ^ (k + 2) +
        2 * errB θ m T k U η (retS θ H T) ∧
      EW θ H (unif m) n (CC m (k + 1) n) ≤ 2 ^ m * η ^ (k + 3) +
        errB θ m T (k + 1) U η (retS θ H T) := by
  have hns := n_small hnX hη hD hU
  have hL : LongBd θ H n T U η fun _ => U := ⟨fun _ => hU, hl, hu, fun _ =>
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) (Nat.cast_nonneg n)).trans hns⟩
  refine ⟨(hL.EW_YY_le h0 h1 hU k).trans (add_le_add_left ?_ _), hL.EW_CC_le h0 h1 hU k⟩
  have hc : (n.choose (k + 2) : ℝ) ≤ (n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
    Nat.choose_le_pow_div (k + 2) n
  have hb := (agreeProb_pos h0 h1 (k + 1)).le
  calc _ ≤ agreeProb θ (k + 1) * ((n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
        ∑ _y : Word m, U ^ (k + 2)) := by gcongr
    _ = bet θ k * ((n : ℝ) ^ (k + 2) * ∑ _y : Word m, U ^ (k + 2)) := by rw [bet]; ring
    _ = bet θ k * (ldk k m n * powMean (fun _ : Word m => U) (k + 2)) := by rw [mul_sum_pow_eq]
    _ = _ := by
        have : powMean (fun _ : Word m => U) (k + 2) = (2 ^ m * U) ^ (k + 2) := by
          rw [powMean, Finset.sum_const, nsmul_eq_mul]
          have := half_pow_mul m
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int]
          push_cast
          rw [← mul_assoc, this, one_mul]
        rw [this]; ring

/-- **Every table.** Here `P` says that the probabilities of the table are small, and `Q` that it
does not mix. -/
theorem every_table (hη1 : η ≤ 1) (hW : 1 ≤ W) (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1) {P Q : Prop}
    (hl : P → ∀ t, T ≤ t → ∀ x y, (chain θ H ^ t) x y ≤ U)
    (hu : P → ∀ t y, wordLaw θ H t y ≤ U)
    (hPQ : P → ¬Q → (∀ t, T ≤ t → ∀ x y, |(chain θ H ^ t) x y - wordLaw θ H T y| ≤ D) ∧
      powMean (hiE θ H T D) (k + 2) ≤ limitMoment θ (k + 2) + Δ ∧
      limitMoment θ (k + 2) - Δ ≤ powMean (loE θ H T D) (k + 2)) :
    |EW θ H (unif m) n (YY m (k + 1) n) - bet θ k * limitMoment θ (k + 2) * ldk k m n| ≤
        goodE θ k m T W X U D η Lb Δ (retS θ H T) + badE θ k m X U Lb P Q ∧
    EW θ H (unif m) n (CC m (k + 1) n) ≤ 2 ^ m * η ^ (k + 3) +
        errB θ m T (k + 1) U η (retS θ H T) + ind (¬P) * X ^ (k + 3) ∧
    (EW θ H (unif m) n fun s =>
        |YY m (k + 1) n s - bet θ k * limitMoment θ (k + 2) * ldk k m n|) ≤
      3 * goodE θ k m T W X U D η Lb Δ (retS θ H T) + badE θ k m X U Lb P Q +
        err₂ k m W X D η + varC θ k * (Lb * Δ) +
        (1 + varC θ k * limitMoment θ (k + 2)) * (1 + √(ldk k m n)) := by
  have hM0 : 0 ≤ limitMoment θ (k + 2) := (limitMoment_pos h0 h1 (k + 2)).le
  have hβ := (bet_pos h0 h1 k).le
  have hl0 := ldk_nonneg k m n
  have hLb : 0 ≤ Lb := hl0.trans hlL
  have hX := X_nonneg hnX
  have hη0 := eta_nonneg hnX hη hD hU
  have hr0 : ∀ j, 0 ≤ errB θ m T j U η (retS θ H T) := fun j =>
    errB_nonneg h0 h1 m T j hU hη0 (retS_nonneg h0 h1 H T)
  have hgC := varC_nonneg h1 k
  have hE2 : 0 ≤ err₂ k m W X D η := by unfold err₂; positivity
  have hE1 : 0 ≤ err₁ k m W X D := by unfold err₁; positivity
  have hrest : 0 ≤ varC θ k * (Lb * Δ) +
      (1 + varC θ k * limitMoment θ (k + 2)) * (1 + √(ldk k m n)) := by
    have := Real.sqrt_nonneg (ldk k m n)
    positivity
  have hgE : 2 * errB θ m T k U η (retS θ H T) ≤ goodE θ k m T W X U D η Lb Δ (retS θ H T) := by
    have : 0 ≤ bet θ k * (Lb * Δ + lossB k T W Lb (X * (1 / 2) ^ m) * limitMoment θ (k + 2)) := by
      unfold lossB; positivity
    unfold goodE; linarith
  have hg0 : 0 ≤ goodE θ k m T W X U D η Lb Δ (retS θ H T) := (by linarith [hr0 k] :
    0 ≤ 2 * errB θ m T k U η (retS θ H T)).trans hgE
  have hbQ : 0 ≤ ind Q * (bet θ k * Lb * ((2 ^ m * U) ^ (k + 2) + limitMoment θ (k + 2))) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  have hbP : 0 ≤ ind (¬P) * (2 * X ^ (k + 2) + bet θ k * Lb * limitMoment θ (k + 2)) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  have hbad0 : 0 ≤ badE θ k m X U Lb P Q := add_nonneg hbQ hbP
  have hY0 : 0 ≤ EW θ H (unif m) n (YY m (k + 1) n) :=
    EW_nonneg H _ h0 h1 unif_nonneg (YY_nonneg (m := m) (k + 1) n)
  set b := bet θ k * limitMoment θ (k + 2) * ldk k m n with hb
  have hb0 : 0 ≤ b := by positivity
  have hbL : b ≤ bet θ k * Lb * limitMoment θ (k + 2) := by
    calc b = bet θ k * ldk k m n * limitMoment θ (k + 2) := by rw [hb]; ring
      _ ≤ _ := by gcongr
  -- the two trivial comparisons
  have triv : ∀ B, EW θ H (unif m) n (YY m (k + 1) n) + b ≤ B →
      |EW θ H (unif m) n (YY m (k + 1) n) - b| ≤ B ∧
        (EW θ H (unif m) n fun s => |YY m (k + 1) n s - b|) ≤ B := by
    intro B hB
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, le_trans ?_ hB⟩
    calc _ ≤ EW θ H (unif m) n fun s => YY m (k + 1) n s + b * 1 :=
          EW_mono H _ h0 h1 unif_nonneg fun s => by
            have := YY_nonneg (m := m) (k + 1) n s
            exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = _ := by rw [EW_add, EW_mul_left, EW_one, sum_unif, mul_one]
  by_cases hP : P
  · obtain ⟨f1, f2⟩ := flat_YY_le (k := k) h0 h1 H hnX hη hD hU (hl hP) (hu hP)
    refine ⟨?_, f2.trans (le_add_of_nonneg_right (mul_nonneg (ind_nonneg _) (by positivity))), ?_⟩
    all_goals by_cases hQ : Q
    · refine (triv _ ?_).1
      have : badE θ k m X U Lb P Q = bet θ k * Lb * ((2 ^ m * U) ^ (k + 2) +
          limitMoment θ (k + 2)) := by
        rw [badE, ind_true hQ, ind_false (not_not.2 hP)]; ring
      rw [this]
      have : bet θ k * ldk k m n * (2 ^ m * U) ^ (k + 2) ≤
        bet θ k * Lb * (2 ^ m * U) ^ (k + 2) := by gcongr
      linarith
    · obtain ⟨g1, g2, g3⟩ := hPQ hP hQ
      refine (good_table h0 h1 H hnX hlL hη hD hU hΔ ⟨hl hP, hu hP, g1⟩ hη1 hW hWm g2 g3).1.trans ?_
      linarith
    · refine ((triv (goodE θ k m T W X U D η Lb Δ (retS θ H T) + badE θ k m X U Lb P Q) ?_).2).trans
        (by linarith)
      have : badE θ k m X U Lb P Q = bet θ k * Lb * ((2 ^ m * U) ^ (k + 2) +
          limitMoment θ (k + 2)) := by
        rw [badE, ind_true hQ, ind_false (not_not.2 hP)]; ring
      rw [this]
      have : bet θ k * ldk k m n * (2 ^ m * U) ^ (k + 2) ≤
        bet θ k * Lb * (2 ^ m * U) ^ (k + 2) := by gcongr
      linarith
    · obtain ⟨g1, g2, g3⟩ := hPQ hP hQ
      refine (good_table h0 h1 H hnX hlL hη hD hU hΔ ⟨hl hP, hu hP, g1⟩ hη1 hW hWm g2 g3).2.trans ?_
      linarith
  · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have t1 : EW θ H (unif m) n (YY m (k + 1) n) ≤ 2 * X ^ (k + 2) :=
      EW_le_const h0 h1 H unif_nonneg sum_unif fun s =>
        (YY_le (k + 1) n s).trans (by gcongr)
    have t2 : EW θ H (unif m) n (CC m (k + 1) n) ≤ X ^ (k + 3) :=
      EW_le_const h0 h1 H unif_nonneg sum_unif fun s =>
        (CC_le (k + 1) n s).trans (pow_le_pow_left₀ hn0 hnX _)
    have hbad : EW θ H (unif m) n (YY m (k + 1) n) + b ≤ badE θ k m X U Lb P Q := by
      unfold badE
      rw [ind_true hP] at hbP ⊢
      linarith
    obtain ⟨u1, u2⟩ := triv _ hbad
    refine ⟨u1.trans (by linarith), ?_, u2.trans (by linarith)⟩
    rw [ind_true hP, one_mul]
    have := hr0 (k + 1)
    have : 0 ≤ 2 ^ m * η ^ (k + 3) := by positivity
    linarith

end fixed

end DetectionPrecedesProfit
