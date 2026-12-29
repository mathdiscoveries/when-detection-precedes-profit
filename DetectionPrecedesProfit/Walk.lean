/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Strings
public import DetectionPrecedesProfit.Tables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walks on a fixed table

`wt θ H s a b` is the product of the probabilities of the ticks of `s` at the times `a ≤ t < b`, and
`EW θ H a n f` is the sum of `f` over walks of `n` ticks whose first word has the weight `a`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ}

/-- The product of the tick probabilities at the times `a ≤ t < b`. -/
noncomputable def wt (θ : ℝ) (H : Table m) (s : Str) (a b : ℕ) : ℝ :=
  ∏ t ∈ Finset.Ico a b, pr θ (H (win m s t) * s (m + t))

/-- The sum of `f` over the walks of `n` ticks, where the first word has weight `a`. -/
noncomputable def EW (θ : ℝ) (H : Table m) (a : Word m → ℝ) (n : ℕ) (f : Str → ℝ) : ℝ :=
  SS (m + n) fun s => a (win m s 0) * wt θ H s 0 n * f s

/-- Weight `1` at the word `x`. -/
noncomputable def single (x : Word m) : Word m → ℝ := fun w => if w = x then 1 else 0

/-- The uniform law on words. -/
noncomputable def unif (m : ℕ) : Word m → ℝ := fun _ => (1 / 2) ^ m

theorem single_nonneg (x w : Word m) : 0 ≤ single x w := by
  rw [single]; split_ifs <;> norm_num

theorem unif_nonneg (w : Word m) : 0 ≤ unif m w := by rw [unif]; positivity

theorem sum_single (x : Word m) : ∑ w, single x w = 1 := by simp [single]

theorem sum_unif : ∑ w : Word m, unif m w = 1 := by
  have := wordLaw_sum 0 (fun _ : Word m => 1) 0
  simp only [wordLaw, pow_zero, Matrix.vecMul_one] at this
  exact this

theorem win_succ (s : Str) (t : ℕ) (e : Sign) :
    win m (Function.update s (m + t) e) (t + 1) = shift (win m s t) e := by
  funext j
  rw [shift, win]
  split_ifs with h
  · rw [Function.update_of_ne (by omega), win]
    exact congrArg s (by simp only; omega)
  · rw [show t + 1 + j.val = m + t by omega, Function.update_self]

theorem wt_loc (θ : ℝ) (H : Table m) (a b : ℕ) : Loc (m + b) fun s => wt θ H s a b :=
  Loc.prod _ fun t ht => by
    have := (Finset.mem_Ico.1 ht).2
    exact (loc_win (by omega)).comp₂ (loc_sign (by omega)) fun w e => pr θ (H w * e)

theorem wt_nonneg {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (s : Str) (a b : ℕ) :
    0 ≤ wt θ H s a b := Finset.prod_nonneg fun _ _ => (pr_pos h0 h1 _).le

theorem wt_succ (θ : ℝ) (H : Table m) (s : Str) {a b : ℕ} (h : a ≤ b) :
    wt θ H s a (b + 1) = wt θ H s a b * pr θ (H (win m s b) * s (m + b)) :=
  Finset.prod_Ico_succ_top h _

theorem wt_split (θ : ℝ) (H : Table m) (s : Str) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    wt θ H s a c = wt θ H s a b * wt θ H s b c := (Finset.prod_Ico_consecutive _ h h').symm

theorem wt_dependsOn (θ : ℝ) (s : Str) (a b : ℕ) :
    DependsOn (fun H : Table m => wt θ H s a b) (win m s '' Set.Ico a b) := fun H H' h => by
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [h (win m s t) ⟨t, Finset.mem_Ico.1 ht, rfl⟩]

/-- The ticks from words that are distinct and not yet used are fair. -/
theorem tm_mul_wt (θ : ℝ) (s : Str) {a b : ℕ} (hab : a ≤ b) {A : Set (Word m)} {F : Table m → ℝ}
    (hF : DependsOn F A) (hA : ∀ t, a ≤ t → t < b → win m s t ∉ A)
    (hd : ∀ t t', a ≤ t → t < t' → t' < b → win m s t ≠ win m s t') :
    (tableMean fun H => F H * wt θ H s a b) = tableMean F * (1 / 2) ^ (b - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp [wt]
  | succ b hab ih =>
    have ih := ih (fun t h h' => hA t h (by omega)) fun t t' h h' h'' => hd t t' h h' (by omega)
    simp only [wt_succ θ _ s hab, ← mul_assoc]
    rw [tm_mul_pr θ (DependsOn.fmul hF (wt_dependsOn θ s a b)), ih, mul_assoc, ← pow_succ,
      Nat.sub_add_comm hab]
    rintro (h | ⟨t, ht, h⟩)
    · exact hA b hab (Nat.lt_succ_self b) h
    · exact hd t b ht.1 ht.2 (Nat.lt_succ_self b) h

section EW

variable {θ : ℝ} (H : Table m) (a : Word m → ℝ)

theorem EW_congr {n : ℕ} {f g : Str → ℝ} (h : ∀ s, f s = g s) : EW θ H a n f = EW θ H a n g := by
  rw [funext h]

theorem EW_add (n : ℕ) (f g : Str → ℝ) :
    EW θ H a n (fun s => f s + g s) = EW θ H a n f + EW θ H a n g := by
  simp only [EW, mul_add, SS_add]

theorem EW_sub (n : ℕ) (f g : Str → ℝ) :
    EW θ H a n (fun s => f s - g s) = EW θ H a n f - EW θ H a n g := by
  simp only [EW, mul_sub, SS_sub]

theorem EW_mul_left (n : ℕ) (b : ℝ) (f : Str → ℝ) :
    EW θ H a n (fun s => b * f s) = b * EW θ H a n f := by
  simp only [EW, ← SS_mul_left]
  exact SS_congr fun s => by ring

theorem EW_mul_right (n : ℕ) (b : ℝ) (f : Str → ℝ) :
    EW θ H a n (fun s => f s * b) = EW θ H a n f * b := by
  simp only [mul_comm _ b, EW_mul_left]

theorem EW_sum {ι : Type*} (n : ℕ) (I : Finset ι) (f : ι → Str → ℝ) :
    EW θ H a n (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, EW θ H a n (f i) := by
  simp only [EW, Finset.mul_sum, SS_sum]

/-- Sum the last tick first. -/
theorem EW_succ (n : ℕ) (f : Str → ℝ) :
    EW θ H a (n + 1) f = EW θ H a n fun s =>
      ∑ e : Sign, pr θ (H (win m s n) * e) * f (Function.update s (m + n) e) := by
  rw [EW, ← add_assoc, SS_succ]
  refine SS_congr fun s => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [wt_succ θ H _ (Nat.zero_le n), (wt_loc θ H 0 n).update, win_update (by omega),
    win_update (by omega), Function.update_self]
  ring

/-- Ticks that `f` does not use may be dropped. -/
theorem EW_loc {n n' : ℕ} (h : n ≤ n') {f : Str → ℝ} (hf : Loc (m + n) f) :
    EW θ H a n' f = EW θ H a n f := by
  induction n', h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [EW_succ, ← ih]
    refine EW_congr H a fun s => ?_
    simp only [(hf.mono (by omega : m + n ≤ m + k)).update]
    rw [← Finset.sum_mul, sum_pr, one_mul]

theorem win_ext_zero (x : Word m) : win m (ext x) 0 = x := by
  funext j
  rw [win, ext, dite_eq_left (by omega)]
  exact congrArg x (Fin.ext (Nat.zero_add _))

theorem SS_word (g : Word m → ℝ) : (SS m fun s => g (win m s 0)) = ∑ w, g w := by
  simp only [SS, win_ext_zero]

theorem EW_zero (f : Str → ℝ) : EW θ H a 0 f = ∑ x : Word m, a x * f (ext x) := by
  simp only [EW, wt, Finset.Ico_self, Finset.prod_empty, mul_one, SS, win_ext_zero]
  rfl

theorem EW_one (n : ℕ) : EW θ H a n (fun _ => 1) = ∑ w, a w := by
  rw [EW_loc H a (Nat.zero_le n) (Loc.const _ _), EW_zero]
  simp only [mul_one]

theorem chain_apply_sum (w : Word m) (g : Word m → ℝ) :
    ∑ y, chain θ H w y * g y = ∑ e : Sign, pr θ (H w * e) * g (shift w e) := by
  simp only [chain, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pr]

/-- The word after `n` ticks has the law `a K ^ n`. -/
theorem EW_last (n : ℕ) (g : Word m → ℝ) :
    EW θ H a n (fun s => g (win m s n)) = ∑ y, Matrix.vecMul a (chain θ H ^ n) y * g y := by
  induction n generalizing g with
  | zero => simp only [EW_zero, win_ext_zero, pow_zero, Matrix.vecMul_one]
  | succ n ih =>
    rw [EW_succ]
    simp only [win_succ]
    rw [ih fun w => ∑ e : Sign, pr θ (H w * e) * g (shift w e), pow_succ, ← Matrix.vecMul_vecMul]
    generalize Matrix.vecMul a (chain θ H ^ n) = v
    have h : ∀ y, Matrix.vecMul v (chain θ H) y = ∑ w, v w * chain θ H w y := fun _ => rfl
    simp only [← chain_apply_sum, h, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring

theorem EW_mono (h0 : 0 < θ) (h1 : θ < 1) (ha : ∀ w, 0 ≤ a w) {n : ℕ} {f g : Str → ℝ}
    (h : ∀ s, f s ≤ g s) : EW θ H a n f ≤ EW θ H a n g :=
  SS_mono fun s => mul_le_mul_of_nonneg_left (h s) (mul_nonneg (ha _) (wt_nonneg h0 h1 H s 0 n))

theorem EW_nonneg (h0 : 0 < θ) (h1 : θ < 1) (ha : ∀ w, 0 ≤ a w) {n : ℕ} {f : Str → ℝ}
    (h : ∀ s, 0 ≤ f s) : 0 ≤ EW θ H a n f :=
  SS_nonneg fun s => mul_nonneg (mul_nonneg (ha _) (wt_nonneg h0 h1 H s 0 n)) (h s)

/-- Dropping the first `t` signs of a string. -/
def drop (t : ℕ) (s : Str) : Str := fun i => s (t + i)

theorem win_drop (s : Str) (t i : ℕ) : win m (drop t s) i = win m s (t + i) :=
  funext fun j => congrArg s (by omega)

theorem drop_update (s : Str) (t i : ℕ) (e : Sign) :
    drop t (Function.update s (t + i) e) = Function.update (drop t s) i e := by
  funext j
  rw [drop]
  by_cases h : j = i
  · rw [h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne h, drop]

theorem Loc.drop {α : Type*} {L : ℕ} {f : Str → α} (h : Loc L f) (t : ℕ) :
    Loc (t + L) fun s => f (drop t s) := fun s s' hs => h _ _ fun i hi => hs _ (by omega)

/-- **The Markov property** at time `t`. -/
theorem EW_markov (t n : ℕ) {f g : Str → ℝ} (hf : Loc (m + t) f) (hg : Loc (m + n) g) :
    EW θ H a (t + n) (fun s => f s * g (drop t s)) =
      ∑ y, EW θ H a t (fun s => if win m s t = y then f s else 0) * EW θ H (single y) n g := by
  induction n generalizing g with
  | zero =>
    have h1 : ∀ y : Word m, EW θ H (single y) 0 g = g (ext y) := fun y => by
      simp [EW_zero, single]
    simp only [h1, ← EW_mul_right, ← EW_sum]
    refine EW_congr H a fun s => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine congrArg (f s * ·) (hg _ _ fun i hi => ?_)
    have hi : i < m := by omega
    rw [DetectionPrecedesProfit.drop, ext, dite_eq_left hi, win]
  | succ n ih =>
    rw [← add_assoc, EW_succ]
    have hg' : Loc (m + n) fun s =>
        ∑ e : Sign, pr θ (H (win m s n) * e) * g (Function.update s (m + n) e) :=
      fun s s' hs => by
        have hw : win m s n = win m s' n := loc_win (by omega) s s' hs
        have hu : ∀ e, g (Function.update s (m + n) e) = g (Function.update s' (m + n) e) :=
          fun e => hg _ _ fun i hi => by
            by_cases h : i = m + n
            · rw [h, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne h, Function.update_of_ne h, hs i (by omega)]
        simp only [hw, hu]
    simp only [EW_succ H _ n]
    rw [← ih hg']
    refine EW_congr H a fun s => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(hf.mono (by omega : m + t ≤ m + (t + n))).update, win_drop,
      show m + (t + n) = t + (m + n) by omega, drop_update]
    ring

end EW

end DetectionPrecedesProfit
