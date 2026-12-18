module
public import WeakUnits.SpatialTransport

@[expose] public section

/-! # Adjoining an arbitrary time face to a rim -/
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

variable {D : Sub (simplex n)} {u : Arrow n m}

def cell (w : Increasing u) (g : Pasting.Below U V)
    (l : ∀ {k} (v : Arrow k n), V.has (v.comp u))
    (p : ∀ {k} (v : Arrow k n), U.has (v.comp u) ↔ D.has v)
    (r : ∀ {k} (v : Arrow k m), V.has v → ¬ U.has v → ∃ t, Arrow.comp t u = v) (S : Shape C) :
    Attachment (rim S U) (rim S V) (fun _ : Unit => board S n) (fun _ => rim S D) where
  atCell _ := towards S u
  old t h := h.imp_right (g t.2)
  land _ t := .inr (l t.2)
  boundary _ t := or_congr Iff.rfl (p t.2)
  cover := by
    intro A t h a
    have e := Or.resolve_left h (fun b => a (.inl b))
    obtain ⟨y,z⟩ := r _ e (fun b => a (.inr b))
    exact ⟨(),(t.1,y),Prod.ext rfl z⟩
  separate := by
    rintro A ⟨⟩ ⟨⟩ f g _ _ h
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (congrArg (fun z : (board S m).obj A => z.1) h) ?_))
    apply Arrow.ext
    exact fun a ha => w.mono (hi := f.2.bound a ha) (hj := g.2.bound a ha)
      (congrArg (fun z : (board S m).obj A => z.2.atV a ha) h)

theorem add (w : Increasing u) (g : Pasting.Below U V)
    (l : ∀ {k} (v : Arrow k n), V.has (v.comp u))
    (p : ∀ {k} (v : Arrow k n), U.has (v.comp u) ↔ D.has v)
    (r : ∀ {k} (v : Arrow k m), V.has v → ¬ U.has v → ∃ t, Arrow.comp t u = v)
    (e : Can T (rim S D) (full _)) : Can T (rim S U) (rim S V) :=
  attach (cell w g l p r S) (fun _ => e) (fun _ _ a => a)

theorem cut (k : SegalFibrant B₀.wreathSystem T) (h : i ≤ m) :
    Can T (rim S (timeCut m i)) (full _) := by
  rw [rim_eq]
  exact from_exact (Flow.relative_test S k.injective (fun _ => product_cut k _ h))

theorem side_iff {t : Arrow n m} :
    (side m i).has t ↔ t.first = i ∧ t.last = i := by
  refine ⟨fun h => ⟨h _ _,h _ _⟩,fun e a h => ?_⟩
  have := t.high a h
  have := t.low a h
  omega

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
