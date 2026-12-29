/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.PerTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The count without marks

`CC m k n` counts all increasing `(k + 2)`-tuples of times with the same word. This file bounds its mean
on every table in the same way as `PerTable` does for the marked count `YY m (k + 1) n`. The main term
has the factor `1 / (k + 2)!` in place of `b_{k+1} / (k + 2)!`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

theorem agreeProb_le_one (h0 : 0 < θ) (h1 : θ < 1) (k : ℕ) : agreeProb θ (k + 1) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [agreeProb]; norm_num
  · exact (agreeProb_lt_one h0 h1 (by omega)).le

/-- The function of window `j` for the index `l`, without marks. -/
noncomputable def FT (W : ℕ) (y : Word m) (l : Σ _ : ℕ, Finset ℕ) (j : ℕ) : Str → ℝ :=
  if j ∈ supp l then gT W y else fun _ => 1

/-- The number of tuples whose times are in distinct windows. -/
noncomputable def ZP (m T W K k : ℕ) (s : Str) : ℝ :=
  ∑ y : Word m, ∑ l ∈ Lam K k, ∏ j ∈ Finset.range K, FT W y l j (dr T W j s)

theorem prod_FT {K k W : ℕ} {l : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) (y : Word m)
    (Φ : ℕ → (Str → ℝ) → ℝ) (hΦ : ∀ j, Φ j (fun _ => 1) = 1) :
    ∏ j ∈ Finset.range K, Φ j (FT W y l j) = ∏ j ∈ supp l, Φ j (gT W y) := by
  rw [← Finset.prod_subset (supp_subset h)]
  · exact Finset.prod_congr rfl fun j hj => by rw [FT, ite_eq_left hj]
  · intro j _ hj
    rw [FT, ite_eq_right hj, hΦ]

theorem ZP_le_CC {T W K n : ℕ} (hn : K * (T + W) ≤ n) (k : ℕ) (s : Str) :
    ZP m T W K (k + 1) s ≤ CC m k n s := by
  rw [ZP, CC_eq]
  refine Finset.sum_le_sum fun y _ => ?_
  set a := Mk (fun _ => True) y s with ha
  set G : ℕ → ℕ := fun j => cnt (fun t => a (j * (T + W) + T + t)) W with hG
  have hgG : ∀ j, gT W y (dr T W j s) = (G j : ℝ) := by
    intro j
    rw [gT, hG]
    congr 2
    funext t
    rw [ha, Mk, dr, win_drop]
    simp
  have hgT : ∀ i, gT W y (dr T W i s) =
      ∑ t ∈ Finset.range W, ind (win m s (i * (T + W) + T + t) = y) := by
    intro i
    rw [gT, cnt_eq_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [dr, win_drop]
  calc _ = ∑ l ∈ Lam K (k + 1), gT W y (dr T W l.1 s) * ∏ j ∈ l.2, (G j : ℝ) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [prod_FT hl y (fun j f => f (dr T W j s)) fun _ => rfl, supp,
          Finset.prod_insert (not_mem_of_Lam hl)]
        congr 1
        exact Finset.prod_congr rfl fun j _ => hgG j
    _ = ∑ i ∈ Finset.range K, gT W y (dr T W i s) *
          ((∑ J ∈ Finset.powersetCard (k + 1) (Finset.range i), ∏ j ∈ J, G j : ℕ) : ℝ) := by
        rw [Lam, Finset.sum_sigma]
        push_cast
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i ∈ Finset.range K, ∑ t ∈ Finset.range W, ind (win m s (i * (T + W) + T + t) = y) *
          ((cnt a (i * (T + W) + T + t)).choose (k + 1) : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hgT, Finset.sum_mul]
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
        exact_mod_cast (sum_powersetCard_le G i (k + 1)).trans (Nat.choose_le_choose (k + 1)
          ((sum_cnt_windows_le a T W i).trans (cnt_mono a (by omega))))
    _ ≤ ∑ t ∈ Finset.range (K * (T + W)), ind (win m s t = y) * ((cnt a t).choose (k + 1) : ℝ) :=
        sum_windows_le (h := fun t => ind (win m s t = y) * ((cnt a t).choose (k + 1) : ℝ))
          (fun t => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)) T W K
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
          fun t _ _ => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)

section fixed

variable (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) {T W n k : ℕ} {X U D η Lb Δ : ℝ}
include h0 h1

/-- The mean over separated windows, from below. -/
theorem EW_ZP_ge (hD0 : 0 ≤ D) (hD : ∀ x y, |(chain θ H ^ T) x y - wordLaw θ H T y| ≤ D) {K : ℕ}
    (hn : K * (T + W) ≤ n) (hW : 1 ≤ W) (k : ℕ) :
    (K.choose (k + 1) : ℝ) * ∑ y, gam θ H T W y ^ (k + 1) -
        2 ^ m * (K.choose (k + 1) : ℝ) * (K * (2 ^ m * D) * (W : ℝ) ^ (k + 1)) ≤
      EW θ H (unif m) n (ZP m T W K k) := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have key : ∀ (y : Word m), ∀ l ∈ Lam K k,
      gam θ H T W y ^ (k + 1) - K * (2 ^ m * D) * (W : ℝ) ^ (k + 1) ≤
        EW θ H (unif m) n fun s => ∏ j ∈ Finset.range K, FT W y l j (dr T W j s) := by
    intro y l hl
    have l1 : ∀ j, Loc (m + W) (FT W y l j) := fun j => by
      unfold FT; split_ifs; exacts [loc_gT W y, Loc.const _ _]
    have h := windows_prod h0 h1 H T W hD0 hD (FT W y l) (fun j => if j ∈ supp l then (W : ℝ) else 1)
      l1 (fun j s => by unfold FT; split_ifs; exacts [gT_nonneg W y s, zero_le_one])
      (fun j s => by unfold FT; split_ifs; exacts [gT_le W y s, le_rfl]) K
    rw [prod_ite_card (supp_subset hl), card_supp hl,
      prod_FT hl y (fun _ f => EW θ H (wordLaw θ H T) W f) fun _ => by
        rw [EW_one, wordLaw_sum]] at h
    simp only [EW_gT, Finset.prod_const] at h
    rw [card_supp hl] at h
    rw [EW_loc H _ hn]
    · have := (abs_le.1 h).1
      linarith
    · refine Loc.prod _ fun j hj => (((l1 j).drop _).mono ?_)
      have := Nat.mul_le_mul_right (T + W) (Finset.mem_range.1 hj : j + 1 ≤ K)
      rw [Nat.succ_mul] at this
      omega
  have e1 : EW θ H (unif m) n (ZP m T W K k) = ∑ y : Word m, ∑ l ∈ Lam K k,
      EW θ H (unif m) n fun s => ∏ j ∈ Finset.range K, FT W y l j (dr T W j s) := by
    unfold ZP
    simp only [EW_sum]
  rw [e1]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun l hl => key y l hl)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul,
    card_Lam, ← Finset.mul_sum]
  push_cast
  ring

/-- The count from above, for any bound of the long-time probabilities. -/
theorem LongBd.EW_CC_le' {Ms : Word m → ℝ} (h : LongBd θ H n T U η Ms) (hU : 0 ≤ U) (k : ℕ) :
    EW θ H (unif m) n (CC m k n) ≤ (n.choose (k + 2) : ℝ) * ∑ y, Ms y ^ (k + 2) +
      errB θ m T k U η (retS θ H T) := by
  have a := h.sum_QQ_le h0 h1 hU (fun _ => True) (fun _ => 1)
    (fun y => by simp only [ind_true trivial, one_mul, sum_pr]) (fun y => le_rfl) k
  rw [EW_congr H _ (CC_eq k n), EW_sum]
  simpa only [one_pow, one_mul, retS] using a

variable (hnX : (n : ℝ) ≤ X) (hlL : ldk k m n ≤ Lb) (hη : X * (U + D) ≤ η) (hW : 1 ≤ W)
  (hD : 0 ≤ D) (hU : 0 ≤ U) (hΔ : 0 ≤ Δ)
include hnX hlL hη hW hD hU hΔ

/-- **Every table, without marks.** The bound is that of `every_table`, divided by `b_{k+1}`. -/
theorem every_table_CC {P Q : Prop}
    (hl : P → ∀ t, T ≤ t → ∀ x y, (chain θ H ^ t) x y ≤ U)
    (hu : P → ∀ t y, wordLaw θ H t y ≤ U)
    (hPQ : P → ¬Q → (∀ t, T ≤ t → ∀ x y, |(chain θ H ^ t) x y - wordLaw θ H T y| ≤ D) ∧
      powMean (hiE θ H T D) (k + 2) ≤ limitMoment θ (k + 2) + Δ ∧
      limitMoment θ (k + 2) - Δ ≤ powMean (loE θ H T D) (k + 2)) :
    agreeProb θ (k + 1) * |EW θ H (unif m) n (CC m k n) -
        limitMoment θ (k + 2) / ((k + 2).factorial : ℝ) * ldk k m n| ≤
      goodE θ k m T W X U D η Lb Δ (retS θ H T) + badE θ k m X U Lb P Q := by
  set b := agreeProb θ (k + 1) with hb
  have hb0 : 0 < b := agreeProb_pos h0 h1 (k + 1)
  have hb1 : b ≤ 1 := agreeProb_le_one h0 h1 k
  have hM0 : 0 ≤ limitMoment θ (k + 2) := (limitMoment_pos h0 h1 (k + 2)).le
  have hβ := (bet_pos h0 h1 k).le
  have hf : (0 : ℝ) < ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hl0 := ldk_nonneg k m n
  have hLb : 0 ≤ Lb := hl0.trans hlL
  have hX := X_nonneg hnX
  have hns := n_small hnX hη hD hU
  have hη0 := eta_nonneg hnX hη hD hU
  have hr0 : 0 ≤ errB θ m T k U η (retS θ H T) :=
    errB_nonneg h0 h1 m T k hU hη0 (retS_nonneg h0 h1 H T)
  have hE1 : 0 ≤ err₁ k m W X D := by unfold err₁; positivity
  have hmain0 : 0 ≤ bet θ k * (Lb * Δ + lossB k T W Lb (X * (1 / 2) ^ m) *
      limitMoment θ (k + 2)) := by unfold lossB; positivity
  have hbQ : 0 ≤ ind Q * (bet θ k * Lb * ((2 ^ m * U) ^ (k + 2) + limitMoment θ (k + 2))) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  have hbP : 0 ≤ ind (¬P) * (2 * X ^ (k + 2) + bet θ k * Lb * limitMoment θ (k + 2)) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  have hG : goodE θ k m T W X U D η Lb Δ (retS θ H T) = bet θ k * (Lb * Δ + lossB k T W Lb
      (X * (1 / 2) ^ m) * limitMoment θ (k + 2)) + 2 * errB θ m T k U η (retS θ H T) +
      err₁ k m W X D := rfl
  have hB : badE θ k m X U Lb P Q = ind Q * (bet θ k * Lb * ((2 ^ m * U) ^ (k + 2) +
      limitMoment θ (k + 2))) + ind (¬P) * (2 * X ^ (k + 2) +
      bet θ k * Lb * limitMoment θ (k + 2)) := rfl
  set E := EW θ H (unif m) n (CC m k n) with hE
  have hE0 : 0 ≤ E := EW_nonneg H _ h0 h1 unif_nonneg (CC_nonneg (m := m) k n)
  have hbE : b * E ≤ E := mul_le_of_le_one_left hE0 hb1
  set c := bet θ k * limitMoment θ (k + 2) * ldk k m n with hc
  have hc0 : 0 ≤ c := by positivity
  have hcL : c ≤ bet θ k * Lb * limitMoment θ (k + 2) := by
    calc c = bet θ k * ldk k m n * limitMoment θ (k + 2) := by rw [hc]; ring
      _ ≤ _ := by gcongr
  have e : b * |E - limitMoment θ (k + 2) / ((k + 2).factorial : ℝ) * ldk k m n| =
      |b * E - c| := by
    rw [← abs_of_pos hb0, ← abs_mul, abs_of_pos hb0, hc, bet]
    congr 1; ring
  rw [e, hG, hB]
  -- the bound from above for a function `Ms` of the word
  have upper : ∀ {Ms : Word m → ℝ}, LongBd θ H n T U η Ms →
      b * E ≤ bet θ k * (ldk k m n * powMean Ms (k + 2)) + errB θ m T k U η (retS θ H T) := by
    intro Ms hL
    have a := mul_le_mul_of_nonneg_left (hL.EW_CC_le' h0 h1 H hU k) hb0.le
    have hS0 : 0 ≤ ∑ y, Ms y ^ (k + 2) :=
      Finset.sum_nonneg fun y _ => pow_nonneg (hL.nonneg y) _
    have hch : (n.choose (k + 2) : ℝ) ≤ (n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
      Nat.choose_le_pow_div (k + 2) n
    calc _ ≤ _ := a
      _ = b * ((n.choose (k + 2) : ℝ) * ∑ y, Ms y ^ (k + 2)) +
          b * errB θ m T k U η (retS θ H T) := mul_add _ _ _
      _ ≤ b * ((n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) * ∑ y, Ms y ^ (k + 2)) +
          errB θ m T k U η (retS θ H T) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch hS0) hb0.le)
          (mul_le_of_le_one_left hr0 hb1)
      _ = _ := by rw [← mul_sum_pow_eq, bet]; ring
  by_cases hP : P
  · rw [ind_false (not_not.2 hP), zero_mul, add_zero]
    by_cases hQ : Q
    · rw [ind_true hQ, one_mul]
      have hL : LongBd θ H n T U η fun _ => U := ⟨fun _ => hU, hl hP, hu hP, fun _ =>
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) (Nat.cast_nonneg n)).trans hns⟩
      have a := upper hL
      have hp : powMean (fun _ : Word m => U) (k + 2) = (2 ^ m * U) ^ (k + 2) := by
        rw [powMean, Finset.sum_const, nsmul_eq_mul]
        have := half_pow_mul m
        simp only [Finset.card_univ, card_strings]
        push_cast
        rw [← mul_assoc, this, one_mul]
      rw [hp] at a
      have a2 : bet θ k * (ldk k m n * (2 ^ m * U) ^ (k + 2)) ≤
          bet θ k * Lb * (2 ^ m * U) ^ (k + 2) := by rw [mul_assoc (bet θ k)]; gcongr
      have a3 : 0 ≤ b * E := by positivity
      rw [abs_le]
      constructor <;> linarith
    · rw [ind_false hQ, zero_mul, add_zero]
      obtain ⟨g1, g2, g3⟩ := hPQ hP hQ
      have hM : Mixed θ H T U D := ⟨hl hP, hu hP, g1⟩
      have a := upper (hM.longBd h0 h1 hns)
      have a2 : bet θ k * (ldk k m n * powMean (hiE θ H T D) (k + 2)) ≤
          c + bet θ k * (Lb * Δ) := by
        calc _ ≤ bet θ k * (ldk k m n * (limitMoment θ (k + 2) + Δ)) := by gcongr
          _ = c + bet θ k * (ldk k m n * Δ) := by rw [hc]; ring
          _ ≤ _ := by gcongr
      have a3 : 0 ≤ bet θ k * (lossB k T W Lb (X * (1 / 2) ^ m) * limitMoment θ (k + 2)) := by
        unfold lossB; positivity
      set K := n / (T + W) with hK
      have hKn : K * (T + W) ≤ n := Nat.div_mul_le_self n (T + W)
      have hKn' : K ≤ n := Nat.div_le_self n (T + W)
      have hKX : (K : ℝ) ≤ X := le_trans (by exact_mod_cast hKn') hnX
      have lo := EW_ZP_ge h0 h1 H hD (g1 T le_rfl) hKn hW (k + 1)
      have lo2 : EW θ H (unif m) n (ZP m T W K (k + 1)) ≤ E :=
        EW_mono H _ h0 h1 unif_nonneg fun s => ZP_le_CC hKn k s
      have main := (hM.eH_near h0 h1 hW hns hM0 hΔ g2 g3).trans
        (goodMain_le (W := W) (T := T) h0 h1 hnX hlL hΔ)
      rw [eH_eq] at main
      have m1 := (abs_le.1 main).1
      have hE2 : 2 ^ m * (K.choose (k + 1 + 1) : ℝ) * (K * (2 ^ m * D) * (W : ℝ) ^ (k + 1 + 1)) ≤
          err₁ k m W X D := by
        have : (K.choose (k + 1 + 1) : ℝ) ≤ X ^ (k + 2) :=
          (choose_cast_le_pow hKn').trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnX _)
        unfold err₁
        calc _ ≤ 2 ^ m * X ^ (k + 2) * (X * (2 ^ m * D) * (W : ℝ) ^ (k + 2)) := by gcongr
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ 2 ^ m * X ^ (k + 2) := by positivity
            linarith
      have l3 := mul_le_mul_of_nonneg_left (lo.trans lo2) hb0.le
      rw [mul_sub] at l3
      have l4 := mul_le_of_le_one_left ((by positivity : (0 : ℝ) ≤ 2 ^ m *
        (K.choose (k + 1 + 1) : ℝ) * (K * (2 ^ m * D) * (W : ℝ) ^ (k + 1 + 1)))) hb1
      rw [mul_add] at hmain0 ⊢
      rw [mul_add] at m1
      rw [abs_le]
      constructor <;> linarith
  · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [ind_true hP, one_mul]
    have t1 : E ≤ X ^ (k + 2) :=
      EW_le_const h0 h1 H unif_nonneg sum_unif fun s =>
        (CC_le k n s).trans (pow_le_pow_left₀ hn0 hnX _)
    have t2 : 0 ≤ X ^ (k + 2) := by positivity
    have a3 : 0 ≤ b * E := by positivity
    rw [abs_le]
    constructor <;> linarith

end fixed

end DetectionPrecedesProfit
