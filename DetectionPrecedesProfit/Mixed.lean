/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Overlap
public import DetectionPrecedesProfit.Mixing
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The counts on one well-mixed table

This file fixes a table whose long transition probabilities are small and hardly depend on the
start. For such a table it compares the marked count `YY` with `β λ M`, where
`λ = n ^ (k + 2) / N ^ (k + 1)`, `β = b_{k+1} / (k + 2)!` and `M = M_{k+2}`. `Mixed.YY_le` is the
bound from above, and `Mixed.eH_near` is the estimate of the main term that the bound from below uses.
The errors are explicit, and later files average them over the table.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Finset (range)

variable {m : ℕ} {θ : ℝ}

/-- `M_r > 0`. It makes the limiting constants positive. -/
theorem limitMoment_pos (h0 : 0 < θ) (h1 : θ < 1) (r : ℕ) : 0 < limitMoment θ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 2 with h | h
    · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · rw [limitMoment_zero]; exact one_pos
      · rw [limitMoment_one]; exact one_pos
    · rw [limitMoment_rec θ h]
      refine div_pos (Finset.sum_pos (fun j hj => ?_) ⟨1, Finset.mem_Ico.2 ⟨le_rfl, h⟩⟩) ?_
      · obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
        have c0 : (0 : ℝ) < r.choose j := by exact_mod_cast Nat.choose_pos j2.le
        exact mul_pos (mul_pos (mul_pos (mul_pos c0 (halfAgree_pos h0 h1 j))
          (halfAgree_pos h0 h1 _)) (ih j j2)) (ih _ (by omega))
      · have := agreeProb_lt_one h0 h1 h
        rw [halfAgree]; linarith

theorem agreeProb_pos (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ) : 0 < agreeProb θ j := by
  have := halfAgree_pos h0 h1 j
  rw [halfAgree] at this; linarith

/-- `λ` for tuples of `k + 2` visits. -/
noncomputable def ldk (k m n : ℕ) : ℝ := (n : ℝ) ^ (k + 2) / ((2 : ℝ) ^ m) ^ (k + 1)

theorem ldk_nonneg (k m n : ℕ) : 0 ≤ ldk k m n := by unfold ldk; positivity

/-- `β = b_{k+1} / (k + 2)!`. -/
noncomputable def bet (θ : ℝ) (k : ℕ) : ℝ := agreeProb θ (k + 1) / ((k + 2).factorial : ℝ)

theorem bet_pos (h0 : 0 < θ) (h1 : θ < 1) (k : ℕ) : 0 < bet θ k :=
  div_pos (agreeProb_pos h0 h1 _) (by exact_mod_cast Nat.factorial_pos _)

theorem mul_sum_pow_eq (k n : ℕ) (v : Word m → ℝ) :
    (n : ℝ) ^ (k + 2) * ∑ y, v y ^ (k + 2) = ldk k m n * powMean v (k + 2) := by
  have h2 : ((2 : ℝ) ^ m) ^ (k + 1) ≠ 0 := by positivity
  rw [powMean_eq v (by omega), ldk, show k + 2 - 1 = k + 1 by omega]
  field_simp

theorem powMean_mono {u v : Word m → ℝ} (hu : ∀ y, 0 ≤ u y) (h : ∀ y, u y ≤ v y) (r : ℕ) :
    powMean u r ≤ powMean v r := by
  unfold powMean
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  have := hu y
  have := h y
  gcongr

/-- The normalized power sums of two functions that are close in `ℓ¹`. -/
theorem powMean_sub_le {u v : Word m → ℝ} {V : ℝ} (hu : ∀ y, |u y| ≤ V) (hv : ∀ y, |v y| ≤ V)
    (j : ℕ) :
    |powMean u (j + 1) - powMean v (j + 1)| ≤
      (j + 1) * (2 ^ m * V) ^ j * ∑ y, |u y - v y| := by
  have hN : (0 : ℝ) ≤ (2 ^ m) ^ j := by positivity
  rw [powMean_eq _ (by omega), powMean_eq _ (by omega), Nat.add_sub_cancel, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hN]
  calc _ ≤ ((2 : ℝ) ^ m) ^ j * ∑ y, |u y - v y| * (j + 1) * V ^ j := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ => ?_)) hN
        refine (abs_pow_sub_pow_le _ _ _).trans ?_
        rw [Nat.add_sub_cancel]
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
          (max_le (hu y) (hv y)) j) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, mul_pow]; ring

/-! ## The number of windows -/

/-- The loss from the ticks outside the windows, on the scale of `λ`. -/
noncomputable def lossB (k T W : ℕ) (Lb Xb : ℝ) : ℝ :=
  (k + 2) * (Lb * (T / W) + (k + 3) * (T + W) * Xb ^ (k + 1))

theorem windows_loss {T W : ℕ} (hW : 1 ≤ W) (k n : ℕ) :
    ldk k m n - lossB k T W (ldk k m n) (n * (1 / 2) ^ m) ≤
      (((n / (T + W) - (k + 2) : ℕ) : ℝ) * W) ^ (k + 2) / ((2 : ℝ) ^ m) ^ (k + 1) := by
  set K := n / (T + W) with hK
  set z : ℝ := ((K - (k + 2) : ℕ) : ℝ) * W with hz
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hW0 : (0 : ℝ) < W := by linarith
  have hKn : K * (T + W) ≤ n := Nat.div_mul_le_self n (T + W)
  have hKn2 : n ≤ K * (T + W) + (T + W) := by
    have : n < K * (T + W) + (T + W) := Nat.lt_div_mul_add (by omega)
    exact this.le
  have r1 : (K : ℝ) * (T + W) ≤ n := by exact_mod_cast hKn
  have r2 : (n : ℝ) ≤ K * (T + W) + (T + W) := by exact_mod_cast hKn2
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have r3 : (K : ℝ) ≤ n / W := by rw [le_div_iff₀ hW0]; nlinarith
  have r4 : (K : ℝ) - (k + 2) ≤ ((K - (k + 2) : ℕ) : ℝ) := by
    have : K ≤ (K - (k + 2)) + (k + 2) := by omega
    have : (K : ℝ) ≤ ((K - (k + 2) : ℕ) : ℝ) + (k + 2) := by exact_mod_cast this
    linarith
  have hz0 : 0 ≤ z := by positivity
  have hzn : z ≤ n := by
    have : ((K - (k + 2) : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K (k + 2)
    calc z ≤ K * W := mul_le_mul_of_nonneg_right this hW0.le
      _ ≤ n := by nlinarith
  have hd : n - z ≤ n * (T / W) + (k + 3) * (T + W) := by
    have a1 : (K : ℝ) * W - (k + 2) * W ≤ z := by
      have := mul_le_mul_of_nonneg_right r4 hW0.le
      linarith
    have a2 : (K : ℝ) * T ≤ n * (T / W) := by
      calc _ ≤ (n / W : ℝ) * T := mul_le_mul_of_nonneg_right r3 hT0
        _ = _ := by ring
    have a3 : (0 : ℝ) ≤ (k + 2) * T := by positivity
    nlinarith
  have hp : (n : ℝ) ^ (k + 2) - z ^ (k + 2) ≤
      (n * (T / W) + (k + 3) * (T + W)) * (k + 2) * (n : ℝ) ^ (k + 1) := by
    have h := (le_abs_self _).trans (abs_pow_sub_pow_le (n : ℝ) z (k + 2))
    rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - z), abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg hz0, max_eq_left hzn, show k + 2 - 1 = k + 1 by omega] at h
    push_cast at h
    exact h.trans (by gcongr)
  have hN : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (k + 1) := by positivity
  rw [le_div_iff₀ hN, sub_mul]
  have e1 : ldk k m n * ((2 : ℝ) ^ m) ^ (k + 1) = (n : ℝ) ^ (k + 2) := by
    rw [ldk, div_mul_cancel₀ _ hN.ne']
  have e2 : lossB k T W (ldk k m n) (n * (1 / 2) ^ m) * ((2 : ℝ) ^ m) ^ (k + 1) =
      (n * (T / W) + (k + 3) * (T + W)) * (k + 2) * (n : ℝ) ^ (k + 1) := by
    have e3 : ((n : ℝ) * (1 / 2) ^ m) ^ (k + 1) * ((2 : ℝ) ^ m) ^ (k + 1) = (n : ℝ) ^ (k + 1) := by
      rw [← mul_pow, mul_assoc, half_pow_mul, mul_one]
    calc _ = (k + 2) * ((ldk k m n * ((2 : ℝ) ^ m) ^ (k + 1)) * (T / W) + (k + 3) * (T + W) *
          (((n : ℝ) * (1 / 2) ^ m) ^ (k + 1) * ((2 : ℝ) ^ m) ^ (k + 1))) := by rw [lossB]; ring
      _ = _ := by rw [e1, e3]; ring
  rw [e1, e2]
  linarith

/-! ## One table -/

/-- From time `T` on, the transition probabilities of the table `H` are at most `U` and within `D`
of the law `ν` of the word at time `T`. All probabilities `u K ^ t (y)` are at most `U`. -/
structure Mixed (θ : ℝ) (H : Table m) (T : ℕ) (U D : ℝ) : Prop where
  long : ∀ t, T ≤ t → ∀ x y, (chain θ H ^ t) x y ≤ U
  uni : ∀ t y, wordLaw θ H t y ≤ U
  near : ∀ t, T ≤ t → ∀ x y, |(chain θ H ^ t) x y - wordLaw θ H T y| ≤ D

/-- The upper estimate `ν + D`. -/
noncomputable def hiE (θ : ℝ) (H : Table m) (T : ℕ) (D : ℝ) (y : Word m) : ℝ := wordLaw θ H T y + D

/-- The lower estimate `(ν - D)⁺`. -/
noncomputable def loE (θ : ℝ) (H : Table m) (T : ℕ) (D : ℝ) (y : Word m) : ℝ :=
  max (wordLaw θ H T y - D) 0

section fixed

variable (h0 : 0 < θ) (h1 : θ < 1) {H : Table m} {T : ℕ} {U D : ℝ} (hM : Mixed θ H T U D)
include h0 h1 hM

omit h0 h1 in
theorem Mixed.D_nonneg : 0 ≤ D :=
  (abs_nonneg _).trans (hM.near T le_rfl (fun _ => 1) fun _ => 1)

theorem Mixed.U_nonneg : 0 ≤ U :=
  (wordLaw_mem h0 h1 H T fun _ => 1).1.trans (hM.uni T _)

omit h0 h1 in
theorem Mixed.wordLaw_near {t : ℕ} (ht : T ≤ t) (y : Word m) :
    |wordLaw θ H t y - wordLaw θ H T y| ≤ D := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have e : ∑ x, ((chain θ H ^ t) x y - wordLaw θ H T y) =
      2 ^ m * (wordLaw θ H t y - wordLaw θ H T y) := by
    rw [Finset.sum_sub_distrib, sum_chain_col, mul_sub]; simp
  have h : |2 ^ m * (wordLaw θ H t y - wordLaw θ H T y)| ≤ 2 ^ m * D := by
    rw [← e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ =>
      hM.near t ht x y).trans (le_of_eq ?_))
    simp
  rw [abs_mul, abs_of_pos h2] at h
  exact le_of_mul_le_mul_left h h2

theorem Mixed.longBd {n : ℕ} {η : ℝ} (hη : n * (U + D) ≤ η) :
    LongBd θ H n T U η (hiE θ H T D) where
  nonneg y := add_nonneg (wordLaw_mem h0 h1 H T y).1 hM.D_nonneg
  long t ht x y := by
    have := (abs_le.1 (hM.near t ht x y)).2
    rw [hiE]; linarith
  uni := hM.uni
  small y := (mul_le_mul_of_nonneg_left (add_le_add_left (hM.uni T y) D)
    (Nat.cast_nonneg n)).trans hη

omit h0 h1 in
theorem Mixed.gam_ge (W : ℕ) (y : Word m) : W * loE θ H T D y ≤ gam θ H T W y ∨
    loE θ H T D y = 0 := by
  by_cases h : 0 ≤ wordLaw θ H T y - D
  · left
    rw [loE, max_eq_left h]
    calc _ = ∑ _j ∈ range W, (wordLaw θ H T y - D) := by simp [mul_sub]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have := (abs_le.1 (hM.wordLaw_near (Nat.le_add_right T j) y)).1
        linarith
  · right
    exact max_eq_right (by linarith)

variable {n W k : ℕ} {η M Δ : ℝ}

/-- **The main term.** It is close to `β λ M`. -/
theorem Mixed.eH_near (hW : 1 ≤ W) (hη : n * (U + D) ≤ η) (hM0 : 0 ≤ M) (hΔ : 0 ≤ Δ)
    (hhi : powMean (hiE θ H T D) (k + 2) ≤ M + Δ) (hlo : M - Δ ≤ powMean (loE θ H T D) (k + 2)) :
    |eH θ H T W (n / (T + W)) (k + 1) - bet θ k * M * ldk k m n| ≤
      bet θ k * (ldk k m n * Δ + lossB k T W (ldk k m n) (n * (1 / 2) ^ m) * M) := by
  set K := n / (T + W) with hK
  have hL := hM.longBd h0 h1 hη
  have hKn : K * (T + W) ≤ n := Nat.div_mul_le_self n (T + W)
  have hKW : (K : ℝ) * W ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left K (Nat.le_add_left W T)).trans hKn
  have hb := (agreeProb_pos h0 h1 (k + 1)).le
  have hβ := (bet_pos h0 h1 k).le
  have hf : (0 : ℝ) < ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hl0 := ldk_nonneg k m n
  have hloss0 : 0 ≤ lossB k T W (ldk k m n) (n * (1 / 2) ^ m) := by unfold lossB; positivity
  have hlo0 : ∀ y, 0 ≤ loE θ H T D y := fun y => le_max_right _ _
  have hg0 := gam_nonneg h0 h1 H T W
  rw [eH_eq]
  have up : agreeProb θ (k + 1) * ((K.choose (k + 1 + 1) : ℝ) * ∑ y, gam θ H T W y ^ (k + 1 + 1)) ≤
      bet θ k * (ldk k m n * (M + Δ)) := by
    have hs : ∑ y, gam θ H T W y ^ (k + 2) ≤ (W : ℝ) ^ (k + 2) * ∑ y, hiE θ H T D y ^ (k + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hg0 y) (gam_le H hL y) _
    have hS0 : 0 ≤ ∑ y, hiE θ H T D y ^ (k + 2) :=
      Finset.sum_nonneg fun y _ => pow_nonneg (hL.nonneg y) _
    have hs0 : 0 ≤ ∑ y, gam θ H T W y ^ (k + 2) :=
      Finset.sum_nonneg fun y _ => pow_nonneg (hg0 y) _
    have hc : (K.choose (k + 2) : ℝ) ≤ (K : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
      Nat.choose_le_pow_div (k + 2) K
    calc _ ≤ agreeProb θ (k + 1) * ((K : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
          ((W : ℝ) ^ (k + 2) * ∑ y, hiE θ H T D y ^ (k + 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hc hs hs0 (by positivity)) hb
      _ = bet θ k * (((K : ℝ) * W) ^ (k + 2) * ∑ y, hiE θ H T D y ^ (k + 2)) := by
          rw [bet, mul_pow]; ring
      _ ≤ bet θ k * ((n : ℝ) ^ (k + 2) * ∑ y, hiE θ H T D y ^ (k + 2)) := by gcongr
      _ ≤ _ := by
          rw [mul_sum_pow_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi hl0) hβ
  have lo : bet θ k * (M * ldk k m n - M * lossB k T W (ldk k m n) (n * (1 / 2) ^ m) -
      ldk k m n * Δ) ≤
      agreeProb θ (k + 1) * ((K.choose (k + 1 + 1) : ℝ) * ∑ y, gam θ H T W y ^ (k + 1 + 1)) := by
    set K' := K - (k + 2) with hK'
    set z : ℝ := (K' : ℝ) * W with hz
    have hs : (W : ℝ) ^ (k + 2) * ∑ y, loE θ H T D y ^ (k + 2) ≤ ∑ y, gam θ H T W y ^ (k + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rcases hM.gam_ge W y with h | h
      · rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg W) (hlo0 y)) h _
      · rw [h, zero_pow (by omega), mul_zero]
        exact pow_nonneg (hg0 y) _
    have hc : (K' : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ (K.choose (k + 2) : ℝ) := by
      rw [div_le_iff₀ hf]
      have h := Nat.pow_sub_le_descFactorial K (k + 2)
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h
      have h2 : K' ^ (k + 2) ≤ (K + 1 - (k + 2)) ^ (k + 2) := Nat.pow_le_pow_left (by omega) _
      have h3 : K' ^ (k + 2) ≤ K.choose (k + 2) * (k + 2).factorial := by
        rw [mul_comm (K.choose _)]; exact h2.trans h
      exact_mod_cast h3
    have hN : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (k + 1) := by positivity
    have hS0 : 0 ≤ ∑ y, loE θ H T D y ^ (k + 2) :=
      Finset.sum_nonneg fun y _ => pow_nonneg (hlo0 y) _
    have hw := windows_loss (m := m) (T := T) hW k n
    rw [← hK, ← hK', ← hz] at hw
    have hzn : z ^ (k + 2) / ((2 : ℝ) ^ m) ^ (k + 1) ≤ ldk k m n := by
      have : (K' : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K (k + 2)
      have hz1 : z ≤ n := (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg W)).trans hKW
      have hz0 : 0 ≤ z := by positivity
      unfold ldk
      gcongr
    set q := z ^ (k + 2) / ((2 : ℝ) ^ m) ^ (k + 1) with hq
    have hq0 : 0 ≤ q := by positivity
    calc _ ≤ bet θ k * (q * powMean (loE θ H T D) (k + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hβ
          have a1 : q * (M - Δ) ≤ q * powMean (loE θ H T D) (k + 2) :=
            mul_le_mul_of_nonneg_left hlo hq0
          have a2 : q * Δ ≤ ldk k m n * Δ := mul_le_mul_of_nonneg_right hzn hΔ
          have a3 := mul_le_mul_of_nonneg_right hw hM0
          nlinarith
      _ = bet θ k * (z ^ (k + 2) * ∑ y, loE θ H T D y ^ (k + 2)) := by
          rw [powMean_eq _ (by omega), show k + 2 - 1 = k + 1 by omega, hq]
          field_simp
      _ = agreeProb θ (k + 1) * ((K' : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
            ((W : ℝ) ^ (k + 2) * ∑ y, loE θ H T D y ^ (k + 2))) := by
          rw [bet, hz, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hc hs (by positivity) (Nat.cast_nonneg _)) hb
  have p1 : 0 ≤ bet θ k * (ldk k m n * Δ) := by positivity
  have p2 : 0 ≤ bet θ k * (lossB k T W (ldk k m n) (n * (1 / 2) ^ m) * M) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The count from above. -/
theorem Mixed.YY_le (hη : n * (U + D) ≤ η) (hhi : powMean (hiE θ H T D) (k + 2) ≤ M + Δ) :
    EW θ H (unif m) n (YY m (k + 1) n) ≤ bet θ k * M * ldk k m n + bet θ k * (ldk k m n * Δ) +
      2 * errB θ m T k U η (∑ y, ret θ H T y / (1 - qq θ)) := by
  have hL := hM.longBd h0 h1 hη
  refine (hL.EW_YY_le h0 h1 (hM.U_nonneg h0 h1) k).trans (add_le_add_left ?_ _)
  have hS0 : 0 ≤ ∑ y, hiE θ H T D y ^ (k + 2) :=
    Finset.sum_nonneg fun y _ => pow_nonneg (hL.nonneg y) _
  have hc : (n.choose (k + 2) : ℝ) ≤ (n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
    Nat.choose_le_pow_div (k + 2) n
  calc _ ≤ agreeProb θ (k + 1) * ((n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
        ∑ y, hiE θ H T D y ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hS0)
          (agreeProb_pos h0 h1 (k + 1)).le
    _ = bet θ k * ((n : ℝ) ^ (k + 2) * ∑ y, hiE θ H T D y ^ (k + 2)) := by rw [bet]; ring
    _ ≤ bet θ k * (ldk k m n * (M + Δ)) := by
        rw [mul_sum_pow_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi (ldk_nonneg k m n))
          (bet_pos h0 h1 k).le
    _ = _ := by ring

end fixed

end DetectionPrecedesProfit
