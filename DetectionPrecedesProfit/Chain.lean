/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Mixing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transition matrix of the hidden table

This file proves `hidden_chain_limits`, from the mixing statement and the moments of the short law.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open MeasureTheory Filter Topology

theorem ind_split {P : Prop} (z : ℝ) : z = ind P * z + ind (¬P) * z := by
  rw [ind_not]; ring

/-- The bound for one table, in the three cases of the proof. -/
theorem sup_bound {m : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {R C : ℕ} (hRC : 2 * R + 1 ≤ C)
    {G : Set (Table m)} {e e₁ : ℝ} (he : 1 ≤ e) (hee : e ≤ e₁) (H : Table m)
    (hG : H ∉ G → ∀ t, C * m ≤ t → ∀ x y,
      |(chain θ H ^ t) x y - wordLaw θ H (C * m) y| ≤ (1 / 4) ^ m) (r : ℕ) :
    ((2 : ℝ) ^ m) ^ r * ∑ y : Word m, ⨆ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t},
        |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ (r + 1) ≤
      2 ^ (r + 1) * (1 / 2) ^ m + 2 ^ (r + 1) * ((e ^ m) ^ r * (ind (Flat θ R e₁ H) *
          ∑ y, |wordLaw θ H (C * m) y - shortLaw θ H y|)) +
        (e ^ m) ^ (r + 1) * ind (H ∈ G) + (2 ^ (r + 1)) ^ m * ind (¬Flat θ R e H) := by
  have : Nonempty (Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t}) :=
    ⟨⟨fun _ => 1, ⟨C * m, by push_cast; exact le_rfl⟩⟩⟩
  have hcard : ∀ z : ℝ, ∑ _y : Word m, z = 2 ^ m * z := fun z => by simp
  have hU0 : 0 ≤ (e / 2) ^ m := by positivity
  have hS0 : 0 ≤ ind (Flat θ R e₁ H) * ∑ y, |wordLaw θ H (C * m) y - shortLaw θ H y| :=
    mul_nonneg (ind_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have a1 : (0 : ℝ) ≤ 2 ^ (r + 1) * (1 / 2) ^ m := by positivity
  have a2 : 0 ≤ 2 ^ (r + 1) * ((e ^ m) ^ r * (ind (Flat θ R e₁ H) *
      ∑ y, |wordLaw θ H (C * m) y - shortLaw θ H y|)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hS0)
  have a3 : 0 ≤ (e ^ m) ^ (r + 1) * ind (H ∈ G) := mul_nonneg (by positivity) (ind_nonneg _)
  have a4 : 0 ≤ (2 ^ (r + 1)) ^ m * ind (¬Flat θ R e H) := mul_nonneg (by positivity) (ind_nonneg _)
  have habs : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ c → b ≤ c → |a - b| ≤ c := fun ha hb hac hbc =>
    abs_le.2 ⟨by linarith, by linarith⟩
  by_cases hF : Flat θ R e H
  swap
  · -- some probability is large
    have h : ∀ y : Word m, (⨆ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t},
        |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ (r + 1)) ≤ 1 := fun y =>
      ciSup_le fun i => by
        obtain ⟨b1, b2⟩ := chain_pow_mem h0 h1 H (i.2 : ℕ) i.1 y
        obtain ⟨b3, b4⟩ := wordLaw_mem h0 h1 H (m / 8) y
        exact pow_le_one₀ (abs_nonneg _) (habs b1 b3 b2 b4)
    have h2 : ((2 : ℝ) ^ m) ^ r * ∑ y : Word m, (⨆ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t},
        |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ (r + 1)) ≤ (2 ^ (r + 1)) ^ m := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (by positivity)).trans
        (le_of_eq ?_)
      rw [hcard, mul_one, ← pow_succ, ← pow_mul, ← pow_mul, mul_comm]
    rw [ind_true hF, mul_one] at a4 ⊢
    linarith
  have hlong : ∀ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t}, C * m ≤ (i.2 : ℕ) := fun i => by
    exact_mod_cast i.2.2
  have hb : 2 * R * m ≤ C * m := Nat.mul_le_mul_right m (by omega)
  by_cases hH : H ∈ G
  · -- the table is flat but not mixing
    have h : ∀ y : Word m, (⨆ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t},
        |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ (r + 1)) ≤ ((e / 2) ^ m) ^ (r + 1) :=
      fun y => ciSup_le fun i => pow_le_pow_left₀ (abs_nonneg _)
        (habs (chain_pow_mem h0 h1 H _ i.1 y).1 (wordLaw_mem h0 h1 H (m / 8) y).1
          (hF.1 _ (hb.trans (hlong i)) i.1 y) (hF.2 _ y)) _
    have h2 : ((2 : ℝ) ^ m) ^ r * ∑ y : Word m, (⨆ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t},
        |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ (r + 1)) ≤ (e ^ m) ^ (r + 1) := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (by positivity)).trans
        (le_of_eq ?_)
      rw [hcard, ← mul_assoc, ← pow_succ, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ two_ne_zero]
    rw [ind_true hH, mul_one] at a3 ⊢
    linarith
  -- the table is flat and mixing
  have hG := hG hH
  set d : Word m → ℝ := fun y => |wordLaw θ H (C * m) y - shortLaw θ H y| with hd
  have hd0 : ∀ y, 0 ≤ d y := fun y => abs_nonneg _
  have hdU : ∀ y, d y ≤ (e / 2) ^ m := fun y =>
    habs (wordLaw_mem h0 h1 H _ y).1 (wordLaw_mem h0 h1 H _ y).1 (hF.2 _ y) (hF.2 _ y)
  have h : ∀ y : Word m, (⨆ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t},
      |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ (r + 1)) ≤
      2 ^ (r + 1) * (((1 / 4) ^ m) ^ (r + 1) + ((e / 2) ^ m) ^ r * d y) := fun y =>
    ciSup_le fun i => by
      have t1 : |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ≤ (1 / 4) ^ m + d y :=
        (abs_sub_le _ (wordLaw θ H (C * m) y) _).trans (add_le_add_left (hG _ (hlong i) i.1 y) _)
      have t2 : ((1 / 4 : ℝ) ^ m + d y) ^ (r + 1) ≤
          2 ^ (r + 1) * (((1 / 4) ^ m) ^ (r + 1) + d y ^ (r + 1)) := by
        have q0 : (0 : ℝ) ≤ (1 / 4) ^ m := by positivity
        rcases le_total ((1 / 4 : ℝ) ^ m) (d y) with hle | hle
        · calc ((1 / 4 : ℝ) ^ m + d y) ^ (r + 1) ≤ (2 * d y) ^ (r + 1) :=
                pow_le_pow_left₀ (add_nonneg q0 (hd0 y)) (by linarith) _
            _ ≤ _ := by
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_add_of_nonneg_left (by positivity)
        · calc ((1 / 4 : ℝ) ^ m + d y) ^ (r + 1) ≤ (2 * (1 / 4) ^ m) ^ (r + 1) :=
                pow_le_pow_left₀ (add_nonneg q0 (hd0 y)) (by linarith) _
            _ ≤ _ := by
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_add_of_nonneg_right (pow_nonneg (hd0 y) _)
      refine (pow_le_pow_left₀ (abs_nonneg _) t1 _).trans (t2.trans ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd0 y) (hdU y) r) (hd0 y)
  have h2 : ((2 : ℝ) ^ m) ^ r * ∑ y : Word m, (⨆ i : Word m × {t : ℕ // ((C : ℕ) : ℝ) * m ≤ t},
      |(chain θ H ^ (i.2 : ℕ)) i.1 y - shortLaw θ H y| ^ (r + 1)) ≤
      2 ^ (r + 1) * (1 / 2) ^ m + 2 ^ (r + 1) * ((e ^ m) ^ r * ∑ y, d y) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (by positivity)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcard, ← Finset.mul_sum]
    have k1 : ((2 : ℝ) ^ m) ^ r * (2 ^ m * ((1 / 4) ^ m) ^ (r + 1)) ≤ (1 / 2) ^ m := by
      calc _ = ((2 : ℝ) ^ m * (1 / 4) ^ m) ^ (r + 1) := by rw [mul_pow, pow_succ]; ring
        _ = ((1 / 2) ^ m) ^ (r + 1) := by rw [← mul_pow]; norm_num
        _ ≤ _ := pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
          (by omega)
    have k2 : ((2 : ℝ) ^ m) ^ r * ((e / 2) ^ m) ^ r = (e ^ m) ^ r := by
      rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ two_ne_zero]
    calc _ = 2 ^ (r + 1) * (((2 : ℝ) ^ m) ^ r * (2 ^ m * ((1 / 4) ^ m) ^ (r + 1))) +
          2 ^ (r + 1) * ((((2 : ℝ) ^ m) ^ r * ((e / 2) ^ m) ^ r) * ∑ y, d y) := by ring
      _ ≤ _ := by rw [k2]; gcongr
  rw [ind_true (hF.mono (by linarith) hee), one_mul] at a2 ⊢
  linarith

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
  constructor
  · obtain ⟨R, hR⟩ := exists_pow_le (qq_pos h0) (qq_lt_one h1) (ε := 1 / 2) (by norm_num)
    obtain ⟨C, G, e₁, hRC, he₁, sG, hG, sd⟩ := mixing h0 h1 hR (δ := 1 / 4) (by norm_num)
    refine ⟨C, fun r hr => ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨e₂, he₂, s2⟩ := sG.exists_mul_pow (r + 1)
    obtain ⟨e₃, he₃, s3⟩ := sd.exists_mul_pow r
    set e := min e₁ (min e₂ e₃) with he
    have he1 : 1 < e := lt_min he₁ (lt_min he₂ he₃)
    have s2 := s2 e he1 ((min_le_right _ _).trans (min_le_left _ _))
    have s3 := s3 e he1 ((min_le_right _ _).trans (min_le_right _ _))
    have s4 := small_not_flat h0 h1 hR he1 (A := 2 ^ (r + 1)) (by positivity)
    have s1 : Small fun m => (1 / 2 : ℝ) ^ m := Small.geom (by norm_num) (by norm_num)
    refine Small.tendsto ((((s1.mul_sub (Sub.const (2 ^ (r + 1)))).add
      (s3.mul_sub (Sub.const (2 ^ (r + 1))))).add (s2.add s4)).mono (hG.mono fun m hG => ?_))
    rw [Nat.add_sub_cancel, abs_of_nonneg (mul_nonneg (by positivity) (tm_nonneg fun H =>
      Finset.sum_nonneg fun y _ => Real.iSup_nonneg fun i => by positivity)), ← tm_mul_left]
    refine (tm_mono fun H => sup_bound h0 h1 hRC he1.le (min_le_left _ _) H (hG H) r).trans
      (le_of_eq ?_)
    simp only [tm_add, tm_mul_left, tm_const]
    ring
  · intro r hr
    refine (small_powMean_shortLaw h0 h1 r).tendsto.congr fun m => tm_congr fun H => ?_
    rw [powMean_eq _ hr]

end DetectionPrecedesProfit
