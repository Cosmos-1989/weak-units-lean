module
public import WeakUnits.EquivalentSubstitutions

@[expose] public section

/-! # The change lemma with the intrinsic equivalence hypothesis -/

namespace WeakUnits.Cells.Plane.Comparison
open Native Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open Pasting.Arc (atEnd Joins Realizes Rel)
open PathCode Ribbon
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type} {Y : Pre (siteCat 2)}

open Theta.Indexed
namespace StrictInput
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} (a b : StrictInput G R)

abbrev Assignment (a : StrictInput G R) := ∀ w, G w → a.toStrictSide.letters w

/-- Keep the objects and all wires, and extend the new assignment freely. -/
def replace (t : a.Assignment) : StrictInput G R :=
  ⟨a.toStrictSide,⟨extension a.toStrictSide.level₂ t,(free_extension a.toStrictSide.level₂ t).1⟩⟩

def equivalent (t : a.Assignment) : Prop :=
  ∀ w (x : G w), a.target.rel2 (a.wire.next.map w) (a.assign w x) (t w x)

theorem replacement (t : a.Assignment) :
    (a.replace t).scene = a.newScene (Subst.rename t) :=
  Site.Label.ext fun s _ => (a.replace t).agrees s

theorem original (t : a.Assignment) : (a.replace t).replace a.assign = a := by
  have h : ((a.replace t).replace a.assign).atTwo = a.atTwo :=
    StrictSide.free_ext (fun _ _ => rfl)
  exact congrArg (fun x => StrictInput.mk a.toStrictSide x) h

theorem reverse (t : a.Assignment) (r : Recognizes a.label) (e : a.equivalent t) :
    (a.replace t).equivalent a.assign :=
  fun w x => (r.two _ _ _).mpr ((r.two _ _ _).mp (e w x)).symm

/-- Lemma 11.1 for changes by actual two-cells. The existence of an
extension on the second side forces the necessary compatibility on that
side, so the equivalence hypothesis is needed on just the first. -/
theorem lemma_11_1_of_equivalence (u : Presents T R) (k : Outer.CompleteSegal T)
    (z : Rect.Multi.Top T) (l : ComponentComparison a.label) (r : ComponentComparison b.label)
    (t : a.Assignment) (s : b.Assignment) (m : a.equivalent t)
    {D : Part (pureNerve (two G))} (i : Below (letters₂ G).core D)
    {g h : (space (letters₂ G).core (Presents.lower₂ R)).obj 1}
    (e : restricted (letters₂ G).core a.scene = atEnd g 0)
    (f : restricted (letters₂ G).core b.scene = atEnd g 1)
    (same : (select _ (letters₂ G).letterGlobes.old).app g =
      (select _ (letters₂ G).letterGlobes.old).app h)
    (w : Joins (select _ i) h (restricted D (a.replace t).scene) (restricted D (b.replace s).scene)) :
    Joins (select _ i) g (restricted D a.scene) (restricted D b.scene) := by
  rw [a.replacement,b.replacement] at w
  exact a.lemma_11_1 b u k l.coverage r.coverage (Subst.rename t) (Subst.rename s)
    ((a.moves_iff _ u k z l).mpr m) i e f same w

end StrictInput

end
end WeakUnits.Cells.Plane.Comparison
