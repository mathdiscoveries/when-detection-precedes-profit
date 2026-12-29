/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strings with a repeated block

A string is irregular if one of its blocks of length `l` occurs at two places. For `0 < θ < 1` and
`l ≥ 1`, a walk of `n` ticks from a uniform word is irregular with probability at most
`(n + 1) n / 2 ^ m + (m + n) ^ 2 / 2 ^ l`, averaged over the table (`tm_irr_le`). The first term bounds the
chance of a contact, and until its first contact the walk is a fair string.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

theorem win_eq_iff {s s' : Str} {i j : ℕ} :
    win m s i = win m s' j ↔ ∀ k < m, s (i + k) = s' (j + k) :=
  ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h k k.isLt⟩

/-- Two different blocks of length `l` among the first `L` signs of `s` are equal. -/
def Irr (l L : ℕ) (s : Str) : Prop :=
  ∃ i i', i < i' ∧ i' + l ≤ L ∧ ∀ k < l, s (i + k) = s (i' + k)

theorem loc_irr (l L : ℕ) : Loc L (Irr l L) := by
  refine fun s s' h => propext (exists_congr fun i => exists_congr fun i' =>
    and_congr_right fun h1 => and_congr_right fun h2 => forall_congr' fun k =>
      imp_congr_right fun hk => ?_)
  rw [h _ (by omega), h _ (by omega)]

theorem Irr.of_win {l L i i' : ℕ} {s : Str} (hl : l ≤ m) (h : i < i') (hL : i' + l ≤ L)
    (hw : win m s i = win m s i') : Irr l L s :=
  ⟨i, i', h, hL, fun k hk => win_eq_iff.1 hw k (by omega)⟩

theorem Irr.mono {l L L' : ℕ} {s : Str} (h : Irr l L s) (hL : L ≤ L') : Irr l L' s := by
  obtain ⟨i, i', h1, h2, h3⟩ := h
  exact ⟨i, i', h1, h2.trans hL, h3⟩

theorem SS_loc {L : ℕ} {f : Str → ℝ} (hf : Loc L f) (k : ℕ) : SS (L + k) f = 2 ^ k * SS L f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, SS_succ, pow_succ', mul_assoc, ← ih, ← SS_mul_left]
    refine SS_congr fun s => ?_
    simp only [(hf.mono (Nat.le_add_right L k)).update, sum_signs]
    ring

theorem SS_irr_le {l L : ℕ} (hl : 1 ≤ l) :
    (SS L fun s => ind (Irr l L s)) ≤ L ^ 2 * (2 ^ L * (1 / 2) ^ l) := by
  have key : ∀ i i', (SS L fun s => ind (i < i' ∧ i' + l ≤ L ∧ ∀ k < l, s (i + k) = s (i' + k))) ≤
      2 ^ L * (1 / 2) ^ l := by
    intro i i'
    by_cases h : i < i' ∧ i' + l ≤ L
    swap
    · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      rw [SS_congr fun s => ind_false fun hs => h ⟨hs.1, hs.2.1⟩, SS_const, mul_zero]
    obtain ⟨h1, h2⟩ := h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
    have h3 : Loc (i' + l) fun s : Str => ind (∀ k < l, s (i + k) = s (i' + k)) := by
      refine fun s s' h => congrArg ind (propext (forall_congr' fun k =>
        imp_congr_right fun hk => ?_))
      rw [h _ (by omega), h _ (by omega)]
    have h4 := SS_prescribed (c := 1) zero_le_one i' (fun _ => 1) (Loc.const _ _)
      (fun _ => zero_le_one) (fun j s => s (i + j)) (fun j => loc_sign (by omega))
      (fun _ _ => 1) (fun _ => Loc.const _ _) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) l
    rw [SS_const, one_pow, one_mul, mul_one] at h4
    have h5 : (SS (i' + l) fun s : Str => ind (∀ k < l, s (i + k) = s (i' + k))) ≤ 2 ^ i' := by
      refine le_trans (SS_mono fun s => ?_) h4
      rw [one_mul]
      by_cases hs : ∀ k < l, s (i + k) = s (i' + k)
      · rw [ind_true hs, Finset.prod_congr rfl fun j hj =>
          ite_eq_left (hs j (Finset.mem_range.1 hj)).symm, Finset.prod_const_one]
      · rw [ind_false hs]
        exact Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
    simp only [h1, h2, true_and]
    rw [SS_loc h3]
    calc (2 : ℝ) ^ d * _ ≤ 2 ^ d * 2 ^ i' := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2 ^ d * 2 ^ i' * (2 * (1 / 2)) ^ l := by
          rw [mul_one_div_cancel two_ne_zero, one_pow, mul_one]
      _ = _ := by rw [mul_pow, pow_add, pow_add]; ring
  calc (SS L fun s => ind (Irr l L s))
      ≤ SS L fun s => ∑ i ∈ Finset.range L, ∑ i' ∈ Finset.range L,
          ind (i < i' ∧ i' + l ≤ L ∧ ∀ k < l, s (i + k) = s (i' + k)) := by
        refine SS_mono fun s => ?_
        refine le_trans (ind_mono (Q := ∃ i ∈ Finset.range L, ∃ i' ∈ Finset.range L,
          (i < i' ∧ i' + l ≤ L ∧ ∀ k < l, s (i + k) = s (i' + k))) ?_)
          ((ind_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ind_exists_le _ _))
        rintro ⟨i, i', h1, h2, h3⟩
        exact ⟨i, Finset.mem_range.2 (by omega), i', Finset.mem_range.2 (by omega), h1, h2, h3⟩
    _ ≤ ∑ _i ∈ Finset.range L, ∑ _i' ∈ Finset.range L, 2 ^ L * (1 / 2) ^ l := by
        simp only [SS_sum]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => key i i'
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- A bound for the probability that a walk of `n` ticks from a uniform word is irregular. -/
noncomputable def irrB (m l n : ℕ) : ℝ := cUni n 0 * (1 / 2) ^ m + (m + n) ^ 2 * (1 / 2) ^ l

theorem irrB_nonneg (m l n : ℕ) : 0 ≤ irrB m l n := by
  have := cUni_nonneg n 0
  unfold irrB; positivity

theorem tm_irr_le (h0 : 0 < θ) (h1 : θ < 1) {l n : ℕ} (hl : 1 ≤ l) :
    (tableMean fun H : Table m => EW θ H (unif m) n fun s => ind (Irr l (m + n) s)) ≤
      irrB m l n := by
  have hA := tm_uni_le (m := m) (θ := θ) (t := n) (F := ∅) (M := 0) h0 h1 (by simp)
    (G := fun _ => 1) (fun _ _ _ => rfl) fun _ => zero_le_one
  simp only [one_mul, tm_const, mul_one] at hA
  have hB : (tableMean fun H : Table m => EW θ H (unif m) n fun s =>
      ind ((∀ i ∈ Finset.range (n + 1), ¬Ct (∅ : Finset (Word m)) s i) ∧ Irr l (m + n) s)) ≤
      (m + n) ^ 2 * (1 / 2) ^ l := by
    rw [tm_EW]
    calc _ ≤ SS (m + n) fun s => (1 / 2) ^ (m + n) * ind (Irr l (m + n) s) := by
          refine SS_mono fun s => ?_
          rw [unif, pow_add]
          by_cases hc : (∀ i ∈ Finset.range (n + 1), ¬Ct (∅ : Finset (Word m)) s i) ∧ Irr l (m + n) s
          · have h := tm_mul_wt (m := m) θ s (Nat.zero_le n) (A := ∅) (F := fun _ => 1)
              (fun _ _ _ => rfl) (fun _ _ _ h => h) fun t t' _ h2 h3 h =>
                hc.1 t' (Finset.mem_range.2 (by omega)) (Or.inr ⟨t, h2, h.symm⟩)
            simp only [one_mul, tm_const, Nat.sub_zero] at h
            rw [h, ind_true hc, ind_true hc.2]
            exact le_of_eq (by ring)
          · rw [ind_false hc, mul_zero, zero_mul]
            exact mul_nonneg (by positivity) (ind_nonneg _)
      _ ≤ (1 / 2) ^ (m + n) * (((m + n : ℕ) : ℝ) ^ 2 * (2 ^ (m + n) * (1 / 2) ^ l)) := by
          rw [SS_mul_left]
          exact mul_le_mul_of_nonneg_left (SS_irr_le hl) (by positivity)
      _ = (2 * (1 / 2)) ^ (m + n) * ((m + n) ^ 2 * (1 / 2) ^ l) := by
          rw [mul_pow (2 : ℝ)]; push_cast; ring
      _ = _ := by rw [mul_one_div_cancel two_ne_zero, one_pow, one_mul]
  rw [irrB]
  refine le_trans ?_ (add_le_add hA hB)
  rw [← tm_add]
  refine tm_mono fun H => ?_
  rw [← EW_add]
  refine EW_mono H _ h0 h1 unif_nonneg fun s => ?_
  refine le_trans (ind_mono fun h => ?_) (ind_or_le _ _)
  by_cases hc : ∃ i ∈ Finset.range (n + 1), Ct (∅ : Finset (Word m)) s i
  · exact Or.inl hc
  · exact Or.inr ⟨fun i hi h' => hc ⟨i, hi, h'⟩, h⟩

end DetectionPrecedesProfit
