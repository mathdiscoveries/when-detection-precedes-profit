/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strings of signs

A string is a function `s : ℕ → Sign`, and `win m s i` is its window of `m` signs from place `i`.
Finite strings of length `L` are the strings `ext x`, and `SS L f` is the sum of `f` over them.
-/

@[expose] public section

namespace DetectionPrecedesProfit

/-- An infinite string of signs. -/
abbrev Str : Type := ℕ → Sign

/-- The window of `m` signs that starts at place `i`. -/
def win (m : ℕ) (s : Str) (i : ℕ) : Word m := fun j => s (i + j.val)

/-- A finite string, continued by the sign `1`. -/
def ext {L : ℕ} (x : Fin L → Sign) : Str := fun i => if h : i < L then x ⟨i, h⟩ else 1

/-- The sum of `f` over the strings of length `L`. -/
noncomputable def SS (L : ℕ) (f : Str → ℝ) : ℝ := ∑ x : Fin L → Sign, f (ext x)

/-- `f s` depends only on the first `L` signs of `s`. -/
def Loc {α : Type*} (L : ℕ) (f : Str → α) : Prop :=
  ∀ s s' : Str, (∀ i < L, s i = s' i) → f s = f s'

theorem Loc.mono {α : Type*} {L L' : ℕ} {f : Str → α} (h : Loc L f) (hL : L ≤ L') : Loc L' f :=
  fun s s' hs => h s s' fun i hi => hs i (hi.trans_le hL)

theorem Loc.const {α : Type*} (L : ℕ) (a : α) : Loc L fun _ => a := fun _ _ _ => rfl

theorem Loc.comp {α β : Type*} {L : ℕ} {f : Str → α} (h : Loc L f) (g : α → β) :
    Loc L fun s => g (f s) := fun s s' hs => congrArg g (h s s' hs)

theorem Loc.comp₂ {α β γ : Type*} {L : ℕ} {f : Str → α} {f' : Str → β} (h : Loc L f)
    (h' : Loc L f') (g : α → β → γ) : Loc L fun s => g (f s) (f' s) :=
  fun s s' hs => by simp only [h s s' hs, h' s s' hs]

theorem Loc.mul {L : ℕ} {f g : Str → ℝ} (h : Loc L f) (h' : Loc L g) :
    Loc L fun s => f s * g s := h.comp₂ h' (· * ·)

theorem Loc.sum {ι : Type*} {L : ℕ} (I : Finset ι) {f : ι → Str → ℝ} (h : ∀ i ∈ I, Loc L (f i)) :
    Loc L fun s => ∑ i ∈ I, f i s :=
  fun s s' hs => Finset.sum_congr rfl fun i hi => h i hi s s' hs

theorem Loc.prod {ι : Type*} {L : ℕ} (I : Finset ι) {f : ι → Str → ℝ} (h : ∀ i ∈ I, Loc L (f i)) :
    Loc L fun s => ∏ i ∈ I, f i s :=
  fun s s' hs => Finset.prod_congr rfl fun i hi => h i hi s s' hs

theorem Loc.forall {ι : Type*} {L : ℕ} {f : ι → Str → Prop} (h : ∀ i, Loc L (f i)) :
    Loc L fun s => ∀ i, f i s :=
  fun s s' hs => propext (forall_congr' fun i => iff_of_eq (h i s s' hs))

theorem Loc.exists {ι : Type*} {L : ℕ} {f : ι → Str → Prop} (h : ∀ i, Loc L (f i)) :
    Loc L fun s => ∃ i, f i s :=
  fun s s' hs => propext (exists_congr fun i => iff_of_eq (h i s s' hs))

theorem loc_sign {i L : ℕ} (h : i < L) : Loc L fun s => s i := fun _ _ hs => hs i h

theorem loc_win {m i L : ℕ} (h : i + m ≤ L) : Loc L fun s => win m s i :=
  fun _ _ hs => funext fun j => hs _ (by omega)

theorem Loc.update {α : Type*} {L : ℕ} {f : Str → α} (h : Loc L f) (s : Str) (e : Sign) :
    f (Function.update s L e) = f s :=
  h _ _ fun _ hi => Function.update_of_ne hi.ne _ _

theorem win_update {m i L : ℕ} (h : i + m ≤ L) (s : Str) (e : Sign) :
    win m (Function.update s L e) i = win m s i := (loc_win h).update s e

theorem ext_snoc {L : ℕ} (x : Fin L → Sign) (e : Sign) :
    ext (Fin.snoc (α := fun _ => Sign) x e) = Function.update (ext x) L e := by
  funext i
  rcases lt_trichotomy i L with h | h | h
  · rw [Function.update_of_ne h.ne, ext, ext, dite_eq_left (by omega), dite_eq_left h]
    exact Fin.snoc_castSucc (α := fun _ => Sign) e x ⟨i, h⟩
  · subst h
    rw [Function.update_self, ext, dite_eq_left (by omega)]
    exact Fin.snoc_last (α := fun _ => Sign) e x
  · rw [Function.update_of_ne h.ne', ext, ext, dite_eq_right (by omega), dite_eq_right (by omega)]

theorem SS_zero (f : Str → ℝ) : SS 0 f = f fun _ => 1 := by
  rw [SS, Fintype.sum_unique]
  congr 1

/-- The last sign of a string is summed first. -/
theorem SS_succ (L : ℕ) (f : Str → ℝ) :
    SS (L + 1) f = SS L fun s => ∑ e : Sign, f (Function.update s L e) := by
  rw [SS, SS, ← (Fin.snocEquiv fun _ : Fin (L + 1) => Sign).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  exact congrArg f (ext_snoc x e)

theorem SS_mono {L : ℕ} {f g : Str → ℝ} (h : ∀ s, f s ≤ g s) : SS L f ≤ SS L g :=
  Finset.sum_le_sum fun _ _ => h _

theorem SS_congr {L : ℕ} {f g : Str → ℝ} (h : ∀ s, f s = g s) : SS L f = SS L g :=
  Finset.sum_congr rfl fun _ _ => h _

theorem SS_nonneg {L : ℕ} {f : Str → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ SS L f :=
  Finset.sum_nonneg fun _ _ => h _

theorem SS_add (L : ℕ) (f g : Str → ℝ) : (SS L fun s => f s + g s) = SS L f + SS L g :=
  Finset.sum_add_distrib

theorem SS_sub (L : ℕ) (f g : Str → ℝ) : (SS L fun s => f s - g s) = SS L f - SS L g :=
  Finset.sum_sub_distrib _ _

theorem SS_mul_left (L : ℕ) (a : ℝ) (f : Str → ℝ) : (SS L fun s => a * f s) = a * SS L f :=
  (Finset.mul_sum _ _ _).symm

theorem SS_mul_right (L : ℕ) (a : ℝ) (f : Str → ℝ) : (SS L fun s => f s * a) = SS L f * a :=
  (Finset.sum_mul _ _ _).symm

theorem SS_sum {ι : Type*} (L : ℕ) (I : Finset ι) (f : ι → Str → ℝ) :
    (SS L fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, SS L (f i) := Finset.sum_comm

theorem card_strings (L : ℕ) : Fintype.card (Fin L → Sign) = 2 ^ L := by simp

theorem SS_const (L : ℕ) (a : ℝ) : (SS L fun _ => a) = 2 ^ L * a := by
  rw [SS, Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_signs (F : Sign → ℝ) : ∑ z : Sign, F z = F 1 + F (-1) := by
  rw [show (Finset.univ : Finset Sign) = {1, -1} by decide, Finset.sum_pair (by decide)]

/-- **Prescribed signs.** Suppose that the event `P` forces each of the signs in the places
`i, …, i + l - 1` to be a function of the signs before it, and that the sign in place `i + j` carries
a weight of at most `c` when it has the forced value. Then these `l` signs cost a factor `c ^ l`. -/
theorem SS_prescribed {c : ℝ} (hc : 0 ≤ c) (i : ℕ) (f : Str → ℝ) (hf : Loc i f) (hf0 : ∀ s, 0 ≤ f s)
    (φ : ℕ → Str → Sign) (hφ : ∀ j, Loc (i + j) (φ j)) (w : ℕ → Str → ℝ)
    (hw : ∀ j, Loc (i + j + 1) (w j)) (hw0 : ∀ j s, 0 ≤ w j s) (hwc : ∀ j s, w j s ≤ c) (l : ℕ) :
    (SS (i + l) fun s => f s * ∏ j ∈ Finset.range l, if s (i + j) = φ j s then w j s else 0) ≤
      c ^ l * SS i f := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← add_assoc, SS_succ]
    refine le_trans (SS_mono (g := fun s => c * (f s * ∏ j ∈ Finset.range l,
      if s (i + j) = φ j s then w j s else 0)) fun s => ?_) ?_
    · have h1 : ∀ e, (∏ j ∈ Finset.range l, if (Function.update s (i + l) e) (i + j) =
          φ j (Function.update s (i + l) e) then w j (Function.update s (i + l) e) else 0) =
          ∏ j ∈ Finset.range l, if s (i + j) = φ j s then w j s else 0 := fun e =>
        Finset.prod_congr rfl fun j hj => by
          have hj := Finset.mem_range.1 hj
          rw [((hφ j).mono (by omega)).update, ((hw j).mono (by omega)).update,
            Function.update_of_ne (by omega)]
      simp only [Finset.prod_range_succ, h1, (hf.mono (Nat.le_add_right i l)).update,
        (hφ l).update, Function.update_self]
      have hP : 0 ≤ ∏ j ∈ Finset.range l, if s (i + j) = φ j s then w j s else 0 :=
        Finset.prod_nonneg fun j _ => by split_ifs; exacts [hw0 j s, le_rfl]
      have h2 : ∑ e : Sign, (if e = φ l s then w l (Function.update s (i + l) e) else 0) ≤ c := by
        rw [Finset.sum_ite_eq' Finset.univ (φ l s), ite_eq_left (Finset.mem_univ _)]
        exact hwc _ _
      calc ∑ e : Sign, f s * ((∏ j ∈ Finset.range l, if s (i + j) = φ j s then w j s else 0) *
            if e = φ l s then w l (Function.update s (i + l) e) else 0)
          = (f s * ∏ j ∈ Finset.range l, if s (i + j) = φ j s then w j s else 0) *
              ∑ e : Sign, (if e = φ l s then w l (Function.update s (i + l) e) else 0) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by ring
        _ ≤ (f s * ∏ j ∈ Finset.range l, if s (i + j) = φ j s then w j s else 0) * c :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (hf0 s) hP)
        _ = _ := by ring
    · rw [SS_mul_left, pow_succ, mul_comm (c ^ l) c, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hc

end DetectionPrecedesProfit
