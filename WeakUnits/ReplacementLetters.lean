module
public import WeakUnits.EquivalenceAtPorts
public import WeakUnits.TracksFromCells

@[expose] public section

/-! # Selecting only equivalence three-cells among arbitrary replacement labels -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison


open Thicken
variable {X : Pre (theta 3)} {R : Pre (siteCat 3)} {q : Presents X R}
    {K : U.Ends → Type} {Q : Choices K}
    {b : Scene K (Lower.restrict R) 0}

structure Replacements (Q : Choices K) (b : Scene K (Lower.restrict R) 0) where
  lab : NatMap (pureNerve (two (Change Q))) ((raised R).level 0)
  left : ∀ {u} (s : (pureNerve (two (Change Q))).obj u),
    ((depart R false).val u).app (lab.app s) = (Change.on (Change.sourceMap Q) b).val s trivial
  right : ∀ {u} (s : (pureNerve (two (Change Q))).obj u),
    ((depart R true).val u).app (lab.app s) = (Change.on (Change.targetMap Q) b).val s trivial

namespace Replacements
variable (F : Replacements Q b)

open Fold.Top (three)

def value (w x y) (t : Q w x y) : (R.obj (Fold.large three)).obj 0 :=
  F.lab.app ((letters₂ (Change Q)).letter ⟨_,⟨x,y,t⟩⟩)

def valid (q : Presents X R) : Choices K :=
  fun w x y => {t : Q w x y // (Fold.invertible three q).has (F.value w x y t)}

def drop (q : Presents X R) : Subst (Change (F.valid q)) (Change Q) :=
  Subst.rename fun _ a => ⟨a.source,a.target,a.cell.val⟩

def chosen (q : Presents X R) : Replacements (F.valid q) b where
  lab := (F.drop q).nerve.seq F.lab
  left s := (F.left _).trans (b.congr _ _ ((F.drop q).nerve_followed (Change.sourceMap Q) s).symm)
  right s := (F.right _).trans (b.congr _ _ ((F.drop q).nerve_followed (Change.targetMap Q) s).symm)

theorem chosen_value (w x y) (t : F.valid q w x y) :
    (F.chosen q).value w x y t = F.value w x y t.val :=
  congrArg (@F.lab.app (peak 2))
    (show (F.drop q).word ((letters₂ _).letter ⟨_,⟨x,y,t⟩⟩) =
       (letters₂ (Change Q)).letter ⟨_,⟨x,y,t.val⟩⟩ from read_inj rfl)

theorem accepts (q : Presents X R) (a : Sigma (Change (F.valid q))) :
    Accepts (F.chosen q).lab q ((letters₂ (Change (F.valid q))).letter a) := by
  obtain ⟨w,x,y,t⟩ := a
  exact (at_globe q _).mpr ((congrArg (Fold.invertible three q).has
    (F.chosen_value w x y t)).mpr t.property)

end Replacements

end Comparison

end
end WeakUnits.Cells.Plane
