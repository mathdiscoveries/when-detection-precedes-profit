/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Step
public import DetectionPrecedesProfit.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The backward tree of a word

The probability that a walk from a uniform word is at the word `y` after `d` steps is a sum over the
backward tree of `y`, one step at a time (`treeZ_succ`, for `m ≥ 1`). Let `m ≥ 1`, `d ≤ m`, and let `y`
satisfy the regularity condition `Reg d y`. Then the moments over the table of `2 ^ m` times this
probability are the numbers `treeMoment θ d r`, which are defined by an exact recursion in `d`
(`tm_treeZ_pow`). For fixed `0 < θ < 1` and `r`, `treeMoment θ d r` converges to the constant `M_r` at a
geometric rate as `d → ∞` (`small_treeMoment`).
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {m : ℕ} {θ : ℝ}

/-! ## The recursion for the moments -/

/-- The moment of order `r` at depth `d`. -/
noncomputable def treeMoment (θ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d + 1, r => ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * halfAgree θ j * halfAgree θ (r - j) *
      treeMoment θ d j * treeMoment θ d (r - j)

theorem halfAgree_zero (θ : ℝ) : halfAgree θ 0 = 1 := by rw [halfAgree, agreeProb]; norm_num

theorem halfAgree_one (θ : ℝ) : halfAgree θ 1 = 1 / 2 := by rw [halfAgree, agreeProb]; ring

theorem halfAgree_pos (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ) : 0 < halfAgree θ j := by
  have : 0 < 1 - θ := by linarith
  rw [halfAgree, agreeProb]; positivity

theorem halfAgree_eq (θ : ℝ) (j : ℕ) : halfAgree θ j = (qq θ ^ j + (1 - qq θ) ^ j) / 2 := by
  rw [halfAgree, agreeProb, qq, show 1 - (1 + θ) / 2 = (1 - θ) / 2 by ring, div_pow, div_pow]
  ring

theorem treeMoment_zero (d : ℕ) : treeMoment θ d 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [treeMoment, ih, halfAgree_zero]

theorem treeMoment_one (d : ℕ) : treeMoment θ d 1 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [treeMoment, Finset.sum_range_succ, Finset.sum_range_zero, ih, treeMoment_zero,
      halfAgree_zero, halfAgree_one, Nat.sub_self, Nat.sub_zero, Nat.choose_zero_right,
      Nat.choose_self]
    norm_num

/-- The closed form of the second moment. -/
theorem treeMoment_two (θ : ℝ) (d : ℕ) :
    treeMoment θ d 2 = rr θ ^ d + 1 / 2 * ∑ i ∈ Finset.range d, rr θ ^ i := by
  induction d with
  | zero => simp [treeMoment]
  | succ d ih =>
    have hr : halfAgree θ 2 = rr θ / 2 := by rw [rr, qq, halfAgree, agreeProb]; ring
    have h : treeMoment θ (d + 1) 2 = rr θ * treeMoment θ d 2 + 1 / 2 := by
      simp only [treeMoment, Finset.sum_range_succ, Finset.sum_range_zero, treeMoment_zero,
        treeMoment_one, halfAgree_zero, halfAgree_one, hr, Nat.sub_self, Nat.sub_zero,
        Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.add_one_sub_one]
      push_cast
      ring
    rw [h, ih, Finset.sum_range_succ' (fun i => rr θ ^ i) d]
    simp only [pow_succ, ← Finset.sum_mul]
    ring

/-- A linear recursion with a factor below one keeps a geometric rate. -/
theorem Small.recursion {x b : ℕ → ℝ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (hb : Small b)
    (hx : ∀ d, x (d + 1) = α * x d + b d) : Small x := by
  obtain ⟨s, hs0, hs1, hs⟩ := hb
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hs
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt h1 hs1)
  have hαr : α < r := (le_max_left _ _).trans_lt hr
  have hsr : s < r := (le_max_right _ _).trans_lt hr
  have hr0 : 0 < r := hs0.trans hsr
  set C := |x d₀| + 1 / (r - α) with hC
  have hC1 : 1 ≤ C * (r - α) := by
    rw [hC, add_mul, one_div_mul_cancel (by linarith)]
    have := mul_nonneg (abs_nonneg (x d₀)) (by linarith : 0 ≤ r - α)
    linarith
  have hC0 : 0 ≤ C := by have : 0 < r - α := by linarith
                         positivity
  have key : ∀ n, |x (d₀ + n)| ≤ C * r ^ n := by
    intro n
    induction n with
    | zero =>
      have : 0 < 1 / (r - α) := by have : 0 < r - α := by linarith
                                   positivity
      simp only [add_zero, pow_zero, mul_one]
      linarith
    | succ n ih =>
      have h2 : |b (d₀ + n)| ≤ r ^ n := (hd₀ _ (Nat.le_add_right _ _)).trans
        ((pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_add_left n d₀)).trans
          (pow_le_pow_left₀ hs0.le hsr.le n))
      rw [← add_assoc, hx]
      calc _ ≤ α * |x (d₀ + n)| + |b (d₀ + n)| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_of_nonneg h0]
        _ ≤ α * (C * r ^ n) + C * (r - α) * r ^ n := by
            refine add_le_add (mul_le_mul_of_nonneg_left ih h0) (h2.trans ?_)
            exact le_mul_of_one_le_left (by positivity) hC1
        _ = _ := by rw [pow_succ]; ring
  refine ((Small.geom hr0 hr').mul_sub (Sub.const (C / r ^ d₀))).mono ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine (key n).trans (le_of_eq ?_)
  rw [pow_add]
  field_simp

theorem Small.sum {ι : Type*} (I : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ I, Small (f i)) :
    Small fun m => ∑ i ∈ I, f i m := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Small.zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The moments of the tree converge at a geometric rate. -/
theorem small_treeMoment (h0 : 0 < θ) (h1 : θ < 1) (r : ℕ) :
    Small fun d => treeMoment θ d r - limitMoment θ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 2 with hr | hr
    · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simpa [treeMoment_zero, limitMoment_zero] using Small.zero
      · simpa [treeMoment_one, limitMoment_one] using Small.zero
    set c : ℕ → ℝ := fun j => (r.choose j : ℝ) * halfAgree θ j * halfAgree θ (r - j) with hc
    have hb : Small fun d => ∑ j ∈ Finset.Ico 1 r, c j *
        (treeMoment θ d j * treeMoment θ d (r - j) - limitMoment θ j * limitMoment θ (r - j)) := by
      refine Small.sum _ fun j hj => ?_
      have hj := Finset.mem_Ico.1 hj
      have s1 := ih j hj.2
      have s2 := ih (r - j) (by omega)
      have h3 := (((s1.mul_sub s2.sub).add ((s1.mul_sub (Sub.const (limitMoment θ (r - j)))))).add
        (s2.mul_sub (Sub.const (limitMoment θ j)))).mul_sub (Sub.const (c j))
      convert h3 using 2 with d
      ring
    have h2 : 2 * halfAgree θ r < 1 := by
      have := agreeProb_lt_one h0 h1 hr
      rw [halfAgree]; linarith
    refine Small.recursion (α := 2 * halfAgree θ r) (by linarith [halfAgree_pos h0 h1 r]) h2 hb
      fun d => ?_
    have hM := limitMoment_rec θ hr
    rw [eq_div_iff (by linarith)] at hM
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f j =
        f 0 + ∑ j ∈ Finset.Ico 1 r, f j + f r := by
      intro f
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [treeMoment, hsplit]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, halfAgree_zero,
      treeMoment_zero, Nat.cast_one, mul_one, one_mul, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ j ∈ Finset.Ico 1 r, c j * (limitMoment θ j * limitMoment θ (r - j)) =
        limitMoment θ r * (1 - 2 * halfAgree θ r) := by
      rw [hM]; exact Finset.sum_congr rfl fun j _ => by rw [hc]; ring
    have e2 : ∑ j ∈ Finset.Ico 1 r, c j * (treeMoment θ d j * treeMoment θ d (r - j)) =
        ∑ j ∈ Finset.Ico 1 r, (r.choose j : ℝ) * halfAgree θ j * halfAgree θ (r - j) *
          treeMoment θ d j * treeMoment θ d (r - j) :=
      Finset.sum_congr rfl fun j _ => by rw [hc]; ring
    rw [e1, e2]
    ring

/-! ## The tree of a word -/

/-- `2 ^ m` times the law of the word after `d` steps. -/
noncomputable def treeZ (θ : ℝ) (H : Table m) (d : ℕ) (y : Word m) : ℝ := 2 ^ m * wordLaw θ H d y

theorem treeZ_zero (H : Table m) (y : Word m) : treeZ θ H 0 y = 1 := by
  rw [treeZ, wordLaw, pow_zero, Matrix.vecMul_one, ← mul_pow, mul_one_div_cancel two_ne_zero,
    one_pow]

theorem treeZ_succ (hm : 0 < m) (H : Table m) (d : ℕ) (y : Word m) :
    treeZ θ H (d + 1) y = ∑ e, treeZ θ H d (pre e y) * pr θ (H (pre e y) * lstS hm y) := by
  simp only [treeZ]
  rw [wordLaw, pow_succ, ← Matrix.vecMul_vecMul, vecMul_chain hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [← mul_assoc]; rfl

theorem treeZ_nonneg (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (d : ℕ) (y : Word m) :
    0 ≤ treeZ θ H d y := mul_nonneg (by positivity) (wordLaw_mem h0 h1 H d y).1

/-- `w` is `j` steps before `y`: the word `w` without its first `j` signs begins `y`. -/
def Back (j : ℕ) (w y : Word m) : Prop := ∀ i i' : Fin m, i'.val = i.val + j → w i' = y i

/-- The words that are `1, …, d` steps before `y`. -/
def treeDep (d : ℕ) (y : Word m) : Set (Word m) := {w | ∃ j, 1 ≤ j ∧ j ≤ d ∧ Back j w y}

/-- The first `m - d` signs of `y` do not occur again in `y` at a distance of at most `d`. -/
def Reg (d : ℕ) (y : Word m) : Prop :=
  ∀ δ, 1 ≤ δ → δ ≤ d → ∃ i i' : Fin m, i.val + d < m ∧ i'.val = i.val + δ ∧ y i' ≠ y i

theorem back_pre (e : Sign) (y : Word m) : Back 1 (pre e y) y := fun i i' h => by
  rw [pre, ite_eq_right (by omega)]
  exact congrArg y (Fin.ext (by simp only; omega))

theorem Back.of_pre {j : ℕ} {e : Sign} {w y : Word m} (h : Back j w (pre e y)) (hj : j < m) :
    Back (j + 1) w y ∧ ∀ i : Fin m, i.val = j → w i = e := by
  refine ⟨fun i i' hi => ?_, fun i hi => ?_⟩
  · rw [h ⟨i.val + 1, by omega⟩ i' (by simp only; omega)]
    exact back_pre e y i _ rfl
  · rw [h ⟨0, by omega⟩ i (by simp only; omega)]
    simp [pre]

theorem treeDep_mono {d d' : ℕ} (h : d ≤ d') (y : Word m) : treeDep d y ⊆ treeDep d' y :=
  fun _ ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2.trans h, h3⟩

theorem treeDep_pre {d : ℕ} (hd : d < m) (e : Sign) (y : Word m) :
    treeDep d (pre e y) ∪ {pre e y} ⊆ treeDep (d + 1) y := by
  rintro w (⟨j, h1, h2, h3⟩ | rfl)
  · exact ⟨j + 1, by omega, by omega, (h3.of_pre (by omega)).1⟩
  · exact ⟨1, le_rfl, by omega, back_pre e y⟩

/-- For a regular word, a word of its tree has only one depth. -/
theorem Reg.depth_unique {d j j' : ℕ} {w y : Word m} (h : Reg d y) (hj : 1 ≤ j) (hjj : j < j')
    (hj' : j' ≤ d) (h1 : Back j w y) (h2 : Back j' w y) : False := by
  obtain ⟨i, i', h3, h4, h5⟩ := h (j' - j) (by omega) (by omega)
  refine h5 ?_
  rw [← h1 i' ⟨i.val + j', by omega⟩ (by simp only; omega), ← h2 i ⟨i.val + j', by omega⟩ rfl]

theorem Reg.pre {d : ℕ} {y : Word m} (h : Reg (d + 1) y) (e : Sign) : Reg d (pre e y) := by
  intro δ h1 h2
  obtain ⟨i, i', h3, h4, h5⟩ := h δ h1 (by omega)
  have hi' := i'.isLt
  refine ⟨⟨i.val + 1, by omega⟩, ⟨i'.val + 1, ?_⟩, by simp only; omega, by simp only; omega, ?_⟩
  · omega
  · intro h
    refine h5 ?_
    rw [← back_pre e y i ⟨i.val + 1, by omega⟩ rfl, ← back_pre e y i' ⟨i'.val + 1, by omega⟩ rfl]
    exact h

theorem treeZ_dependsOn (hm : 0 < m) {d : ℕ} : ∀ (_ : d ≤ m) (y : Word m),
    DependsOn (fun H : Table m => treeZ θ H d y) (treeDep d y) := by
  induction d with
  | zero => intro _ y H H' _; simp only [treeZ_zero]
  | succ d ih =>
    intro hd y H H' h
    simp only [treeZ_succ hm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h' : ∀ w ∈ treeDep d (pre e y) ∪ {pre e y}, H w = H' w := fun w hw =>
      h w (treeDep_pre (by omega) e y hw)
    rw [h' (pre e y) (Or.inr rfl)]
    exact congrArg (· * _) (ih (by omega) (pre e y) fun w hw => h' w (Or.inl hw))

/-- **Moments of a regular tree.** -/
theorem tm_treeZ_pow (hm : 0 < m) {d : ℕ} : ∀ (_ : d ≤ m) {y : Word m} (_ : Reg d y) (r : ℕ),
    (tableMean fun H : Table m => treeZ θ H d y ^ r) = treeMoment θ d r := by
  induction d with
  | zero => intro _ y _ r; simp only [treeZ_zero, one_pow, tm_const]; rfl
  | succ d ih =>
    intro hd y hy r
    set X : Sign → Table m → ℝ := fun e H => treeZ θ H d (pre e y) *
      pr θ (H (pre e y) * lstS hm y) with hX
    have hdep : ∀ e j, DependsOn (fun H => X e H ^ j) (treeDep d (pre e y) ∪ {pre e y}) := by
      intro e j H H' h
      have := DependsOn.fmul (treeZ_dependsOn (θ := θ) hm (by omega : d ≤ m) (pre e y))
        (dependsOn_entry (pre e y) fun a => pr θ (a * lstS hm y)) h
      exact congrArg (· ^ j) this
    have hself : ∀ e, pre e y ∉ treeDep d (pre e y) := by
      rintro e ⟨j, h1, h2, h3⟩
      exact hy.depth_unique (j := 1) (j' := j + 1) le_rfl (by omega) (by omega) (back_pre e y)
        (h3.of_pre (by omega)).1
    have hdisj : Disjoint (treeDep d (pre 1 y) ∪ {pre 1 y}) (treeDep d (pre (-1) y) ∪ {pre (-1) y}) := by
      have hd' : ∀ e, ∀ w ∈ treeDep d (pre e y) ∪ {pre e y}, ∃ j, j ≤ d ∧ Back (j + 1) w y ∧
          ∀ i : Fin m, i.val = j → w i = e := by
        rintro e w (⟨j, h1, h2, h3⟩ | rfl)
        · exact ⟨j, h2, h3.of_pre (by omega)⟩
        · exact ⟨0, Nat.zero_le d, back_pre e y, fun i hi => by simp [pre, hi]⟩
      refine Set.disjoint_left.2 fun w h1 h2 => ?_
      obtain ⟨j, a1, a2, a3⟩ := hd' _ w h1
      obtain ⟨j', b1, b2, b3⟩ := hd' _ w h2
      rcases lt_trichotomy j j' with h | h | h
      · exact hy.depth_unique (by omega) (by omega : j + 1 < j' + 1) (by omega) a2 b2
      · have := (a3 ⟨j, by omega⟩ rfl).symm.trans (b3 ⟨j, by omega⟩ h)
        exact absurd this (by decide)
      · exact hy.depth_unique (by omega) (by omega : j' + 1 < j + 1) (by omega) b2 a2
    have hmom : ∀ e j, (tableMean fun H => X e H ^ j) = treeMoment θ d j * halfAgree θ j := by
      intro e j
      simp only [hX, mul_pow]
      have h1 : DependsOn (fun H : Table m => treeZ θ H d (pre e y) ^ j) (treeDep d (pre e y)) :=
        fun H H' h => congrArg (· ^ j) (treeZ_dependsOn (θ := θ) hm (by omega) (pre e y) h)
      rw [tm_mul_entry h1 (hself e) fun a => pr θ (a * lstS hm y) ^ j, ih (by omega) (hy.pre e) j,
        halfAgree_eq]
      congr 1
      rcases Int.units_eq_one_or (lstS hm y) with h | h <;> rw [h] <;>
        simp only [mul_one, one_mul, neg_mul, neg_neg, pr_one, pr_neg_one, add_comm]
    simp only [treeZ_succ hm, sum_signs]
    calc _ = tableMean fun H => ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
          (X 1 H ^ j * X (-1) H ^ (r - j)) := by
          refine tm_congr fun H => ?_
          rw [show (treeZ θ H d (pre 1 y) * pr θ (H (pre 1 y) * lstS hm y) +
            treeZ θ H d (pre (-1) y) * pr θ (H (pre (-1) y) * lstS hm y)) = X 1 H + X (-1) H from rfl,
            add_pow]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [tm_sum, treeMoment]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [tm_mul_left, tm_mul_of_disjoint hdisj (hdep 1 j) (hdep (-1) (r - j)), hmom, hmom]
          ring

end DetectionPrecedesProfit
