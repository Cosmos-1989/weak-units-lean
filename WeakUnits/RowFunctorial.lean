module
public import WeakUnits.CompleteRows
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # A natural injective replacement for objectwise Kan diagrams -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
noncomputable section

def fibrantMap (f : Transform X Y) : Transform (fibrantModel X) (fibrantModel Y) :=
  Entire.transform (Ran.map (Ran.identical (Wide.all C)) (Entire.asMor f))

theorem replace_natural (f : Transform X Y) :
    (replace X).thenMap (fibrantMap f) = f.thenMap (replace Y) :=
  congrArg Entire.transform (Ran.unit_natural (Ran.identical (Wide.all C)) (Entire.asMor f))

theorem fibrant_id (X : Pre C) : fibrantMap (Transform.id X) = Transform.id (fibrantModel X) := rfl

theorem fibrant_comp (f : Transform X Y) (g : Transform Y Z) :
    fibrantMap (f.thenMap g) = (fibrantMap f).thenMap (fibrantMap g) := rfl

theorem replace_fibrant {X : Pre C} (k : ∀ x, KanObject (X.obj x)) :
    InjectiveFibrant (fibrantModel X) :=
  Entire.to_full (Ran.replaced (P := Entire.whole X) k)

theorem replace_iff (f : Transform X Y) (s) :
    HEquiv ((fibrantMap f).val s) ↔ HEquiv (f.val s) := by
  constructor
  · intro h
    have e : HEquiv (((replace X).thenMap (fibrantMap f)).val s) :=
      (replace_equiv X s).comp h
    rw [replace_natural] at e
    exact HEquiv.cancel_right (replace_equiv Y s) e
  intro h
  have e : HEquiv ((f.thenMap (replace Y)).val s) := h.comp (replace_equiv Y s)
  rw [← replace_natural] at e
  exact HEquiv.cancel_left (replace_equiv X s) e

open Outer (CompleteSegal)
variable {X Y : Pre (theta n)}

theorem reverse (k : InjectiveFibrant X) (f : Transform X Y) (w : ∀ x, HEquiv (f.val x)) :
    ∃ u : Transform Y X, ∀ x, HEquiv (u.val x) := by
  obtain ⟨s,e⟩ := (Entire.into_equiv w k).onto (Transform.id X).plain
  rw [← Transform.plain_forget s] at e
  refine ⟨Transform.forget s,fun x => HEquiv.cancel_left (w x) ?_⟩
  exact HEquiv.transport (Realization.at_shape (a := f.thenMap (Transform.forget s))
    (b := Transform.id X) e x).symm ⟨Pasting.identity _,.refl _,.refl _⟩

theorem complete_transfer (k : CompleteSegal X) (l : InjectiveFibrant Y)
    (f : Transform X Y) (w : ∀ x, HEquiv (f.val x)) : CompleteSegal Y :=
  k.complete.replace (Boundary.good k.fibrant _) (Pasting.discrete_kan _) l f w

theorem complete_reflect (k : InjectiveFibrant X) (l : CompleteSegal Y)
    (f : Transform X Y) (w : ∀ x, HEquiv (f.val x)) : CompleteSegal X := by
  obtain ⟨u,d⟩ := reverse k f w
  exact complete_transfer l k u d

end
end Row

end Positive
end WeakUnits.Theta
