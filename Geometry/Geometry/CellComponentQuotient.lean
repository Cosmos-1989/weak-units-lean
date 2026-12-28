module
public import Geometry.BoundaryCoverage
public import WeakUnits.CellEquivalence
public import WeakUnits.CanonicalCoverage

@[expose] public section

/-! # The intrinsic quotient of cells determined by a labelling -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}

/-- Each fibre of the surjection is exactly one intrinsic cell class. -/
structure Classifies {I K : Type} (r : I → I → Prop) (f : I → K) : Prop where
  onto : Function.Surjective f
  detects : ∀ x y, r x y ↔ f x = f y

namespace Classifies
variable {I K L : Type} {r : I → I → Prop} {f : I → K}

def quotient (c : Classifies r f) : Quot r ≃ K :=
  Equiv.ofBijective (Quot.lift f fun {x y} => (c.detects x y).mp) (by
    constructor
    · intro u v
      refine Quot.inductionOn u fun x => Quot.inductionOn v fun y h => ?_
      exact Quot.sound ((c.detects x y).mpr h)
    intro k
    obtain ⟨i,p⟩ := c.onto k
    exact ⟨Quot.mk r i,p⟩)

theorem quotient_mk (c : Classifies r f) (i : I) : c.quotient (Quot.mk r i) = f i := rfl

theorem exact (c : Classifies r f) (x y : I) : Quot.mk r x = Quot.mk r y ↔ r x y :=
  c.quotient.injective.eq_iff.symm.trans (c.detects x y).symm

theorem post (c : Classifies r f) (e : K ≃ L) : Classifies r (e ∘ f) :=
  ⟨e.surjective.comp c.onto,fun x y => (c.detects x y).trans e.injective.eq_iff.symm⟩

end Classifies

variable {U : Tower w S n} {Y : B → Pre (theta n)} (q : Recognition.Family U Y)

def cell (a : B) (x : U.layer.X a) :=
  send q a (name U x)

theorem cell_onto (s : Covers U q) (a : B) : Function.Surjective (cell q a) := by
  have u : PositiveFamily.Test U q := (PositiveFamily.restriction q).mpr s
  have h : ∀ b, Function.Surjective (send q b) := by
    apply (hits q).mpr
    cases U <;> exact u.1
  intro z
  obtain ⟨t,r⟩ := h a z
  exact ⟨read U t,(congrArg (send q a) (Tower.Coord.name_read t)).trans r⟩

end
end WeakUnits.Geometry.RecognitionTest
