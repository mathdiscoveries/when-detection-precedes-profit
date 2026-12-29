/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Windows
public import DetectionPrecedesProfit.Testing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fair law

The fair law is the only law of the record with a uniform initial word under which every tick is
centered given the signs before it. Under the fair law two windows at different places agree with
probability at most `2 ^ (-m)`, so the mean number of pairs of times with the same context is at most
`(n choose 2) / 2 ^ m`. For `0 < θ < 1` this also bounds the total variation distance between the
fair law and the hidden-table law.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m n : ℕ} {θ : ℝ}

/-- **The martingale null.** Let `P` be a probability distribution on records under which the initial
word is uniform. Suppose that, for every time `t`, the tick at time `t` has conditional mean `0`
given the signs before it. Then `P` is the fair law. -/
theorem fair_of_martingale {P : Record m n → ℝ}
    (hstart : ∀ w : Word m, prob P {x | start x = w} = (1 / 2) ^ m)
    (hmean : ∀ (t : Fin n) (F : Record m n → ℝ), (∀ x y, AgreeBefore t x y → F x = F y) →
      mean P (fun x => F x * signVal (tick x t)) = 0) : P = fairProb m n := by
  funext z
  have key : ∀ j ≤ n, prob P {x | ∀ i : Fin (m + n), i.val < m + j → x i = z i} =
      (1 / 2) ^ (m + j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [add_zero, ← hstart (start z)]
      congr 1
      ext x
      constructor
      · intro h
        exact funext fun i => h (Fin.castAdd n i) i.isLt
      · intro h i hi
        exact congrFun h ⟨i.val, hi⟩
    | succ j ih =>
      intro hj
      set t : Fin n := ⟨j, hj⟩ with ht
      set F : Record m n → ℝ := fun x => ind (∀ i : Fin (m + n), i.val < m + j → x i = z i) with hF
      have hFp : ∀ x y, AgreeBefore t x y → F x = F y := fun x y h =>
        congrArg ind (propext (forall_congr' fun i => imp_congr_right fun hi => by rw [h i hi]))
      have e : ∀ x : Record m n, ind (∀ i : Fin (m + n), i.val < m + (j + 1) → x i = z i) =
          1 / 2 * F x + signVal (tick z t) / 2 * (F x * signVal (tick x t)) := by
        intro x
        have hiff : (∀ i : Fin (m + n), i.val < m + (j + 1) → x i = z i) ↔
            (∀ i : Fin (m + n), i.val < m + j → x i = z i) ∧ tick x t = tick z t := by
          constructor
          · exact fun h => ⟨fun i hi => h i (by omega), h (Fin.natAdd m t) (by simp [ht])⟩
          · rintro ⟨h1, h2⟩ i hi
            rcases Nat.lt_or_ge i.val (m + j) with h | h
            · exact h1 i h
            · have : i = Fin.natAdd m t := Fin.ext (by simp [ht]; omega)
              rw [this]; exact h2
        rw [show ind (∀ i : Fin (m + n), i.val < m + (j + 1) → x i = z i) =
          ind ((∀ i : Fin (m + n), i.val < m + j → x i = z i) ∧ tick x t = tick z t) from
          congrArg ind (propext hiff), ind_and]
        have h3 : ind (tick x t = tick z t) =
            1 / 2 + signVal (tick z t) / 2 * signVal (tick x t) := by
          rcases Int.units_eq_one_or (tick x t) with a | a <;>
            rcases Int.units_eq_one_or (tick z t) with b | b <;> rw [a, b]
          · rw [ind_true rfl]; norm_num [signVal]
          · rw [ind_false (by decide)]; norm_num [signVal]
          · rw [ind_false (by decide)]; norm_num [signVal]
          · rw [ind_true rfl]; norm_num [signVal]
        rw [h3]; ring
      have ih := ih (by omega)
      rw [prob_eq_mean] at ih ⊢
      have ih' : mean P F = (1 / 2) ^ (m + j) := ih
      have e2 : mean P (fun x => ind (x ∈ {x : Record m n | ∀ i : Fin (m + n),
          i.val < m + (j + 1) → x i = z i})) =
          mean P fun x => 1 / 2 * F x + signVal (tick z t) / 2 * (F x * signVal (tick x t)) :=
        Finset.sum_congr rfl fun x _ => congrArg (P x * ·) (e x)
      rw [e2, mean_add, mean_mul_left, mean_mul_left, ih', hmean t F hFp, ← add_assoc, pow_succ]
      ring
  have h := key n le_rfl
  have hs : {x : Record m n | ∀ i : Fin (m + n), i.val < m + n → x i = z i} = {z} := by
    ext x
    exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => by rw [h]⟩
  rw [hs, prob_eq_mean, mean, Finset.sum_eq_single z] at h
  · rwa [ind_true (Set.mem_singleton z), mul_one] at h
  · intro x _ hx
    rw [ind_false (show ¬x ∈ ({z} : Set (Record m n)) from hx), mul_zero]
  · exact fun h => absurd (Finset.mem_univ z) h

theorem mean_fair (f : Str → ℝ) :
    mean (fairProb m n) (fun x : Record m n => f (ext x)) = (1 / 2) ^ (m + n) * SS (m + n) f := by
  rw [SS, Finset.mul_sum]; rfl

/-- Two windows of a fair string, which may overlap: the later one is prescribed by the signs before
it. -/
theorem SS_win_repeat {i t L : ℕ} (hi : i < t) (hL : t + m ≤ L) :
    (SS L fun s => ind (win m s i = win m s t)) ≤ 2 ^ L * (1 / 2) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  have h3 : Loc (t + m) fun s : Str => ind (win m s i = win m s t) :=
    ((loc_win (by omega)).comp₂ (loc_win (by omega)) (· = ·)).ind
  have h4 := SS_prescribed (c := 1) zero_le_one t (fun _ => 1) (Loc.const _ _)
    (fun _ => zero_le_one) (fun j s => s (i + j)) (fun j => loc_sign (by omega))
    (fun _ _ => 1) (fun _ => Loc.const _ _) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) m
  rw [SS_const, one_pow, one_mul, mul_one] at h4
  have h5 : (SS (t + m) fun s : Str => ind (win m s i = win m s t)) ≤ 2 ^ t := by
    refine le_trans (SS_mono fun s => ?_) h4
    rw [one_mul]
    by_cases hs : win m s i = win m s t
    · have hs' := win_eq_iff.1 hs
      rw [ind_true hs, Finset.prod_congr rfl fun j hj =>
        ite_eq_left (hs' j (Finset.mem_range.1 hj)).symm, Finset.prod_const_one]
    · rw [ind_false hs]
      exact Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
  rw [SS_loc h3]
  calc (2 : ℝ) ^ d * _ ≤ 2 ^ d * 2 ^ t := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 ^ d * 2 ^ t * (2 * (1 / 2)) ^ m := by
        rw [mul_one_div_cancel two_ne_zero, one_pow, mul_one]
    _ = _ := by rw [mul_pow, pow_add, pow_add]; ring

/-- The mean number of repeated contexts of a fair record. -/
theorem mean_fair_npair :
    mean (fairProb m n) (fun x => (npair m n (ext x) : ℝ)) ≤ (n.choose 2 : ℝ) * (1 / 2) ^ m := by
  rw [mean_fair fun s => (npair m n s : ℝ)]
  have e : ∀ s : Str, (npair m n s : ℝ) =
      ∑ t ∈ Finset.range n, ∑ i ∈ Finset.range t, ind (win m s i = win m s t) := by
    intro s
    rw [npair]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := cnt_all_eq s t (win m s t)
    rw [← Nat.cast_add, nS, nS, ← h, cnt_eq_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg ind (propext (and_iff_left trivial))
  have h2 : (SS (m + n) fun s => (npair m n s : ℝ)) ≤
      (n.choose 2 : ℝ) * (2 ^ (m + n) * (1 / 2) ^ m) := by
    simp only [e, SS_sum]
    calc _ ≤ ∑ t ∈ Finset.range n, ∑ _i ∈ Finset.range t, (2 : ℝ) ^ (m + n) * (1 / 2) ^ m :=
          Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun i hi =>
            SS_win_repeat (Finset.mem_range.1 hi) (by have := Finset.mem_range.1 ht; omega)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← Finset.sum_mul]
          congr 1
          have := sum_choose 1 n
          simpa only [Nat.choose_one_right] using this
  calc _ ≤ (1 / 2 : ℝ) ^ (m + n) * ((n.choose 2 : ℝ) * (2 ^ (m + n) * (1 / 2) ^ m)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (n.choose 2 : ℝ) * (1 / 2) ^ m * ((1 / 2) ^ (m + n) * 2 ^ (m + n)) := by ring
    _ = _ := by rw [half_pow_mul, mul_one]

/-- **The bound `(n choose 2) / N` of Section 7.** The two laws agree on records without a repeated
context, so the fair law can replace `P_θ` in the count of repetitions. -/
theorem tvDist_le_choose (h0 : 0 < θ) (h1 : θ < 1) :
    tvDist (fairProb m n) (hiddenProb θ m n) ≤ (n.choose 2 : ℝ) * (1 / 2) ^ m := by
  refine le_trans ?_ mean_fair_npair
  have hP := hiddenProb_nonneg (m := m) (n := n) h0 h1
  set M := mean (fairProb m n) (fun x => (npair m n (ext x) : ℝ)) with hM
  set d : Record m n → ℝ := fun x => fairProb m n x - hiddenProb θ m n x with hd
  have hsum : ∑ x, d x = 0 := by
    rw [hd, Finset.sum_sub_distrib, sum_fairProb, sum_hiddenProb, sub_self]
  have hup : ∀ x, d x ≤ fairProb m n x * (npair m n (ext x) : ℝ) := by
    intro x
    rcases Nat.eq_zero_or_pos (npair m n (ext x)) with h | h
    · simp only [hd]; rw [hiddenProb_eq_fair h0 h1 h, h]; simp
    · have h2 : (1 : ℝ) ≤ npair m n (ext x) := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h2 (fairProb_nonneg x)
      have := hP x
      simp only [hd]; linarith
  have hB : ∀ B : Set (Record m n), ∑ x, ind (x ∈ B) * d x ≤ M := by
    intro B
    rw [hM, mean]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 : 0 ≤ fairProb m n x * (npair m n (ext x) : ℝ) :=
      mul_nonneg (fairProb_nonneg x) (Nat.cast_nonneg _)
    by_cases hx : x ∈ B
    · rw [ind_true hx, one_mul]; exact hup x
    · rw [ind_false hx, zero_mul]; exact h2
  refine ciSup_le fun A => ?_
  have e : prob (fairProb m n) A - prob (hiddenProb θ m n) A = ∑ x, ind (x ∈ A) * d x := by
    rw [prob_eq_mean, prob_eq_mean, mean, mean, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [hd]; ring
  have hc : ∑ x, ind (x ∈ A) * d x = -∑ x, ind (x ∈ Aᶜ) * d x := by
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ind (x ∈ Aᶜ) = 1 - ind (x ∈ A) from ind_not _]; ring
  rw [e, abs_le]
  exact ⟨by rw [hc]; linarith [hB Aᶜ], hB A⟩

end DetectionPrecedesProfit
