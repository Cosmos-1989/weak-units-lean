module
public import WeakUnits.ChosenRepresentatives
public import WeakUnits.EquivalenceOnWords

@[expose] public section

/-! # Building labels of equivalences on every word and every face -/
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

namespace Replacements
variable (F : Replacements Q b)

open Fold.Top (three)

variable (q : Presents X R) (k : SegalFibrant (Support.thetaSystem 3) X) (c : Fold.Complete three X)

def labels (k : SegalFibrant (Support.thetaSystem 3) X) (c : Fold.Complete three X) :
    Labels (changes q) (F.valid q) b where
  lab := AllWords.lift (F.chosen q).lab (F.accepts q) k c
  left := (F.chosen q).left
  right := (F.chosen q).right
  cell := F.read
  reads w x y i := Subtype.ext (F.chosen_value w x y i)

theorem covers (p : F.Covers) : (F.labels q k c).Covers :=
  fun w x y t => F.represents p w x y t

end Replacements

end Comparison

end
end WeakUnits.Cells.Plane
