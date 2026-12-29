/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Tree
public import DetectionPrecedesProfit.Sibling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The moments of the short law

`μ` is the law of the word after `h = ⌊m / 8⌋` steps from a uniform word. This file shows that, for fixed
`0 < θ < 1` and every natural number `r`, `2 ^ (-m) * ∑ y, (2 ^ m * μ y) ^ r` tends to `M_r` in mean square
over the table, at an exponential rate in `m`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {m : ℕ} {θ : ℝ}

/-- `2 ^ (-m) * ∑ y, (2 ^ m * v y) ^ r`. -/
noncomputable def powMean {m : ℕ} (v : Word m → ℝ) (r : ℕ) : ℝ :=
  (1 / 2) ^ m * ∑ y, (2 ^ m * v y) ^ r

theorem half_pow_mul (m : ℕ) : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
  rw [← mul_pow, one_div_mul_cancel two_ne_zero, one_pow]

theorem powMean_eq (v : Word m → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    powMean v r = (2 ^ m) ^ (r - 1) * ∑ y, v y ^ r := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [powMean, mul_pow, ← Finset.mul_sum, Nat.add_sub_cancel]
  rw [pow_succ, ← mul_assoc]
  congr 1
  calc _ = ((1 / 2 : ℝ) ^ m * 2 ^ m) * (2 ^ m) ^ q := by ring
    _ = _ := by rw [half_pow_mul, one_mul]

theorem SS_pair (F : Word m → Word m → ℝ) :
    (SS (m + m) fun s => F (win m s 0) (win m s m)) = ∑ y, ∑ z, F y z := by
  have h : ∀ s : Str, F (win m s 0) (win m s m) = ∑ z, F (win m s 0) z * ind (win m s m = z) := by
    intro s
    rw [Finset.sum_eq_single (win m s m) (fun z _ hz => by rw [ind_false hz.symm, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), ind_true rfl, mul_one]
  rw [SS_congr h, SS_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [SS_win_eq m ((loc_win (by omega)).comp fun w => F w z) z, SS_word fun w => F w z]

theorem not_reg_irr {D : ℕ} (hD : D < m) {s : Str} {i : ℕ} (h : ¬Reg D (win m s i)) :
    Irr (m - D) (i + m) s := by
  simp only [Reg, not_forall, not_exists, not_and, not_not] at h
  obtain ⟨δ, h1, h2, h⟩ := h
  refine ⟨i, i + δ, by omega, by omega, fun k hk => ?_⟩
  have := h ⟨k, by omega⟩ ⟨k + δ, by omega⟩ (by simp only; omega) rfl
  simp only [win] at this
  rw [← this]
  exact congrArg s (by omega)

theorem not_disjoint_irr {D : ℕ} (hD : D < m) {s : Str}
    (h : ¬Disjoint (treeDep D (win m s 0)) (treeDep D (win m s m))) :
    Irr (m - D) (m + m) s := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨w, ⟨j, h1, h2, h3⟩, ⟨j', h1', h2', h3'⟩⟩ := h
  rcases le_total j j' with hj | hj
  · refine ⟨j' - j, m, by omega, by omega, fun k hk => ?_⟩
    have a := h3 ⟨j' - j + k, by omega⟩ ⟨k + j', by omega⟩ (by simp only; omega)
    have b := h3' ⟨k, by omega⟩ ⟨k + j', by omega⟩ rfl
    simp only [win, Nat.zero_add] at a b
    exact a.symm.trans b
  · refine ⟨0, m + (j - j'), by omega, by omega, fun k hk => ?_⟩
    have a := h3 ⟨k, by omega⟩ ⟨k + j, by omega⟩ rfl
    have b := h3' ⟨j - j' + k, by omega⟩ ⟨k + j, by omega⟩ (by simp only; omega)
    simp only [win, Nat.zero_add] at a b ⊢
    rw [← a, b]
    exact congrArg s (by omega)

/-- Most pairs of words have regular and disjoint trees. -/
theorem sum_bad_pairs {D : ℕ} (hD : D < m) :
    ∑ y : Word m, ∑ z : Word m,
      ind (¬(Reg D y ∧ Reg D z ∧ Disjoint (treeDep D y) (treeDep D z))) ≤
      3 * ((2 * m) ^ 2 * (2 ^ m * 2 ^ m * (1 / 2) ^ (m - D))) := by
  rw [← SS_pair fun y z => ind (¬(Reg D y ∧ Reg D z ∧ Disjoint (treeDep D y) (treeDep D z)))]
  have h := SS_irr_le (l := m - D) (L := m + m) (by omega)
  calc _ ≤ SS (m + m) fun s => 3 * ind (Irr (m - D) (m + m) s) := by
        refine SS_mono fun s => ?_
        by_cases hI : Irr (m - D) (m + m) s
        · rw [ind_true hI]
          linarith [ind_le_one (¬(Reg D (win m s 0) ∧ Reg D (win m s m) ∧
            Disjoint (treeDep D (win m s 0)) (treeDep D (win m s m))))]
        · rw [ind_false hI, ind_false, mul_zero]
          rw [not_not]
          refine ⟨by_contra fun h => hI ((not_reg_irr hD h).mono (by omega)),
            by_contra fun h => hI (not_reg_irr hD h), by_contra fun h => hI (not_disjoint_irr hD h)⟩
    _ ≤ _ := by
        rw [SS_mul_left]
        refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by norm_num)
        push_cast
        rw [pow_add]; ring

/-- The bound for the mean square distance between the moments of the law at depth `D` and `M_r`. -/
noncomputable def shortB (θ : ℝ) (r m D : ℕ) : ℝ :=
  (treeMoment θ D r - limitMoment θ r) ^ 2 +
    3 * ((2 * m) ^ 2 * (1 / 2) ^ (m - D)) *
      (2 * cUni D (2 * r * D + 1) ^ (2 * r) + 2 * limitMoment θ r ^ 2)

theorem tm_powMean_sq_le (h0 : 0 < θ) (h1 : θ < 1) {D : ℕ} (hD : D < m) (r : ℕ) :
    (tableMean fun H : Table m => (powMean (wordLaw θ H D) r - limitMoment θ r) ^ 2) ≤
      shortB θ r m D := by
  classical
  set M := limitMoment θ r with hM
  set B := 2 * cUni D (2 * r * D + 1) ^ (2 * r) + 2 * M ^ 2 with hB
  have hm : 0 < m := by omega
  have hcard : ∑ _y : Word m, (1 : ℝ) = 2 ^ m := by simp
  have e1 : ∀ H : Table m, powMean (wordLaw θ H D) r - M =
      (1 / 2) ^ m * ∑ y, (treeZ θ H D y ^ r - M) := by
    intro H
    rw [Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [show ∑ _y : Word m, M = (∑ _y : Word m, (1 : ℝ)) * M by simp, hcard, ← mul_assoc,
      half_pow_mul, one_mul]
  -- the mean square of one deviation
  have hsq : ∀ y : Word m, (tableMean fun H : Table m => (treeZ θ H D y ^ r - M) ^ 2) ≤ B := by
    intro y
    have h := tm_wordLaw_pow_le (m := m) h0 h1 D y (2 * r)
    have h2 : (tableMean fun H : Table m => treeZ θ H D y ^ (2 * r)) ≤
        cUni D (2 * r * D + 1) ^ (2 * r) := by
      simp only [treeZ, mul_pow _ _ (2 * r), tm_mul_left]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
      rw [← mul_pow]
      congr 1
      calc _ = cUni D (2 * r * D + 1) * ((1 / 2) ^ m * 2 ^ m) := by ring
        _ = _ := by rw [half_pow_mul, mul_one]
    calc _ ≤ tableMean fun H : Table m => 2 * treeZ θ H D y ^ (2 * r) + 2 * M ^ 2 := by
          refine tm_mono fun H => ?_
          rw [mul_comm 2 r, pow_mul]
          nlinarith [sq_nonneg (treeZ θ H D y ^ r + M)]
      _ ≤ _ := by rw [tm_add, tm_mul_left, tm_const, hB]; linarith
  have hB0 : 0 ≤ B := (tm_nonneg fun H => sq_nonneg _).trans (hsq fun _ => 1)
  -- one pair
  have hpair : ∀ y z : Word m, (tableMean fun H : Table m =>
      (treeZ θ H D y ^ r - M) * (treeZ θ H D z ^ r - M)) ≤ (treeMoment θ D r - M) ^ 2 +
        B * ind (¬(Reg D y ∧ Reg D z ∧ Disjoint (treeDep D y) (treeDep D z))) := by
    intro y z
    by_cases hgood : Reg D y ∧ Reg D z ∧ Disjoint (treeDep D y) (treeDep D z)
    · rw [ind_false (not_not.2 hgood), mul_zero, add_zero]
      have hd : ∀ y, DependsOn (fun H : Table m => treeZ θ H D y ^ r - M) (treeDep D y) :=
        fun y H H' h => congrArg (· ^ r - M) (treeZ_dependsOn (θ := θ) hm hD.le y h)
      rw [tm_mul_of_disjoint hgood.2.2 (hd y) (hd z), tm_sub, tm_sub, tm_const,
        tm_treeZ_pow hm hD.le hgood.1, tm_treeZ_pow hm hD.le hgood.2.1, sq]
    · rw [ind_true hgood, mul_one]
      calc _ ≤ tableMean fun H : Table m => (1 / 2) * (treeZ θ H D y ^ r - M) ^ 2 +
            (1 / 2) * (treeZ θ H D z ^ r - M) ^ 2 := by
            refine tm_mono fun H => ?_
            nlinarith [sq_nonneg ((treeZ θ H D y ^ r - M) - (treeZ θ H D z ^ r - M))]
        _ ≤ B := by
            rw [tm_add, tm_mul_left, tm_mul_left]
            linarith [hsq y, hsq z]
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  calc _ = (1 / 2) ^ m * (1 / 2) ^ m * ∑ y : Word m, ∑ z : Word m, tableMean fun H : Table m =>
        (treeZ θ H D y ^ r - M) * (treeZ θ H D z ^ r - M) := by
        simp only [← tm_sum, ← tm_mul_left]
        refine tm_congr fun H => ?_
        rw [e1, ← Finset.sum_mul_sum]; ring
    _ ≤ (1 / 2) ^ m * (1 / 2) ^ m * ∑ y : Word m, ∑ z : Word m, ((treeMoment θ D r - M) ^ 2 +
          B * ind (¬(Reg D y ∧ Reg D z ∧ Disjoint (treeDep D y) (treeDep D z)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hpair y z
    _ ≤ (1 / 2) ^ m * (1 / 2) ^ m * (2 ^ m * 2 ^ m * (treeMoment θ D r - M) ^ 2 +
          B * (3 * ((2 * m) ^ 2 * (2 ^ m * 2 ^ m * (1 / 2) ^ (m - D))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_bad_pairs hD) hB0)
        simp only [Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul]
        push_cast; ring
    _ = ((1 / 2) ^ m * 2 ^ m) ^ 2 * shortB θ r m D := by rw [shortB]; ring
    _ = _ := by rw [half_pow_mul, one_pow, one_mul]

theorem Small.comp_eighth {f : ℕ → ℝ} (hf : Small f) : Small fun m => f (m / 8) := by
  obtain ⟨r, h0, h1, h⟩ := hf
  exact (Small.geom_eighth h0 h1).mono
    ((Nat.tendsto_div_const_atTop (by norm_num : (8 : ℕ) ≠ 0)).eventually h)

theorem Sub.eighth : Sub fun m => ((m / 8 : ℕ) : ℝ) :=
  Sub.nat.mono (Eventually.of_forall fun m => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.div_le_self m 8)

theorem small_shortB (h0 : 0 < θ) (h1 : θ < 1) (r : ℕ) : Small fun m => shortB θ r m (m / 8) := by
  have s1 := (small_treeMoment h0 h1 r).comp_eighth
  have s2 : Small fun m => (1 / 2 : ℝ) ^ (m - m / 8) :=
    (Small.geom_eighth (r := 1 / 2) (by norm_num) (by norm_num)).mono
      (Eventually.of_forall fun m => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have p1 : Sub fun m => cUni (m / 8) (2 * r * (m / 8) + 1) := by
    unfold cUni
    push_cast
    exact (Sub.eighth.add (Sub.const 1)).mul
      ((((Sub.const (2 * r)).mul Sub.eighth).add (Sub.const 1)).add Sub.eighth)
  have s3 := ((s2.mul_sub (((Sub.const 2).mul Sub.nat).pow 2)).mul_sub (Sub.const 3)).mul_sub
    (((Sub.const 2).mul (p1.pow (2 * r))).add (Sub.const (2 * limitMoment θ r ^ 2)))
  refine ((s1.mul_sub s1.sub).add s3).mono (Eventually.of_forall fun m => ?_)
  rw [shortB, abs_of_nonneg]
  · exact le_of_eq (by ring)
  · have := cUni_nonneg (m / 8) (2 * r * (m / 8) + 1)
    positivity

/-- **The moments of the short law**, with a rate. -/
theorem small_powMean_shortLaw (h0 : 0 < θ) (h1 : θ < 1) (r : ℕ) :
    Small fun m => tableMean fun H : Table m =>
      (powMean (shortLaw θ H) r - limitMoment θ r) ^ 2 := by
  refine (small_shortB h0 h1 r).mono ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [abs_of_nonneg (tm_nonneg fun H => sq_nonneg _)]
  exact tm_powMean_sq_le h0 h1 (by omega) r

/-- A mean absolute value is small if the mean square is. -/
theorem Small.of_sq {f : ∀ m, Table m → ℝ} (h : Small fun m => tableMean fun H => f m H ^ 2) :
    Small fun m => tableMean fun H => |f m H| := by
  obtain ⟨r, h0, h1, h⟩ := h
  have hs0 : 0 < √r := Real.sqrt_pos.2 h0
  have hs1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  refine ((Small.geom hs0 hs1).mul_sub (Sub.const 1)).mono (h.mono fun m hm => ?_)
  have hp : 0 < √r ^ m := by positivity
  have hrr : √r ^ m * √r ^ m = r ^ m := by rw [← mul_pow, Real.mul_self_sqrt h0.le]
  rw [abs_of_nonneg (tm_nonneg fun H => abs_nonneg _), mul_one]
  have h2 : ∀ H, √r ^ m * |f m H| ≤ (√r ^ m * √r ^ m + f m H ^ 2) / 2 := fun H => by
    nlinarith [sq_nonneg (√r ^ m - |f m H|), sq_abs (f m H)]
  have h3 := tm_mono h2
  rw [tm_mul_left] at h3
  have h4 : (tableMean fun H => (√r ^ m * √r ^ m + f m H ^ 2) / 2) =
      (r ^ m + tableMean fun H => f m H ^ 2) / 2 := by
    simp only [div_eq_mul_inv, tm_mul_right, tm_add, tm_const, hrr]
  rw [h4] at h3
  have h5 := (le_abs_self _).trans hm
  have h6 : √r ^ m * (tableMean fun H => |f m H|) ≤ √r ^ m * √r ^ m := by rw [hrr]; linarith
  exact le_of_mul_le_mul_left h6 hp

end DetectionPrecedesProfit
