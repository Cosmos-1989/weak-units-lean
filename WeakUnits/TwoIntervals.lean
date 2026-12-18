module
public import WeakUnits.TimeAttachment

@[expose] public section

/-! # Splitting a time simplex at its first interior vertex -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

namespace Transport
open Square (pieces)
open Repetition (ground)
variable {U V : Sub (simplex m)} {G H L : Part (board S m)}

def early (n : Nat) : Sub (simplex (n+1)) where
  has t := t.last ≤ 1
  stable f t h := Nat.le_trans (t.high _ (f.bound _ _)) h

def late (n : Nat) : Sub (simplex (n+1)) where
  has t := 1 ≤ t.first
  stable f t h := Nat.le_trans h (t.low _ (f.bound _ _))

def before (n : Nat) : Arrow 1 (n+1) :=
  ⟨fun a _ => a,fun _ h => Nat.le_trans h (Nat.succ_le_succ (Nat.zero_le _)),
    fun _ _ _ _ h => h⟩

def after (n : Nat) : Arrow n (n+1) :=
  ⟨fun a _ => a+1,fun _ h => Nat.succ_le_succ h,fun _ _ _ _ h => Nat.succ_le_succ h⟩

theorem before_inc (n) : Increasing (before n) := fun _ _ _ _ h => h
theorem after_inc (n) : Increasing (after n) := fun _ _ _ _ h => Nat.succ_lt_succ h

theorem before_factor {t : Arrow k (n+1)} (h : (early n).has t) :
    ∃ a, Arrow.comp a (before n) = t :=
  ⟨⟨t.atV,fun _ z => Nat.le_trans (t.high _ z) h,t.mono⟩,rfl⟩

theorem after_factor {t : Arrow k (n+1)} (h : (late n).has t) :
    ∃ a, Arrow.comp a (after n) = t := by
  refine ⟨⟨fun a ha => t.atV a ha - 1,fun a ha => by have := t.bound a ha; omega,
    fun _ _ l r w => Nat.sub_le_sub_right (t.mono _ _ l r w) 1⟩,Arrow.ext ?_⟩
  exact fun a ha => Nat.sub_add_cancel (Nat.le_trans h (t.low a ha))

theorem first_period (k : SegalFibrant B₀.wreathSystem T) :
    Can T (rim S (side (n+1) 0)) (rim S (early n)) :=
  add (before_inc n) (fun _ e => Nat.le_trans (Nat.le_of_eq (e _ _)) (Nat.zero_le _))
    (fun v => v.last_le) (fun _ => Iff.rfl) (fun _ h _ => before_factor h)
    (interval k _ (i := 0) (by decide))

theorem second_period (e : Can T (rim S (side n i)) (full _)) :
    Can T (rim S (side (n+1) (i+1))) (rim S (late n)) := by
  refine add (after_inc n) (fun t h => ?_) (fun v => Nat.succ_le_succ (Nat.zero_le _))
    (fun t => ?_) (fun _ h _ => after_factor h) e
  · exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Nat.le_of_eq (h _ _).symm)
  exact ⟨fun h a ha => Nat.succ.inj (h a ha),fun h a ha => congrArg Nat.succ (h a ha)⟩

theorem add_early (k : SegalFibrant B₀.wreathSystem T) :
    Can T (rim S (late n)) (rim S (timeCut (n+1) 1)) := by
  refine add (before_inc n) (fun _ h => .inr h) (fun t => .inl t.last_le)
    ?_ (fun t h v => before_factor (h.resolve_right v)) (interval k _ (i := 1) (Nat.le_refl _))
  intro a t
  rw [side_iff]
  change 1 ≤ t.first ↔ _
  have := t.first_le
  have := t.last_le
  omega

theorem add_late (e : Can T (rim S (side n 0)) (full _)) :
    Can T (rim S (early n)) (rim S (timeCut (n+1) 1)) := by
  refine add (after_inc n) (fun _ h => .inl h) (fun t => .inr (Nat.succ_le_succ (Nat.zero_le _)))
    ?_ (fun t h v => after_factor (h.resolve_left v)) e
  intro a t
  rw [side_iff]
  change t.last + 1 ≤ 1 ↔ _
  have := t.first_le
  omega

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
