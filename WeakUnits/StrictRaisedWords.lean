module
public import WeakUnits.StrictAlphabet

@[expose] public section

/-! # Reading chosen three-cells by both products in the target -/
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

open AtThree (truncate)
open Native.String (bead point)
open Thicken (front raise)
variable {R : Pre (siteCat 4)} {G : U.Ends → Type}

namespace StrictSide
variable (f : StrictSide U R)

abbrev high := (AtThree.middle f.target).atShape ((raise 0).obj (theta 0).pt)
abbrev values := f.wire.next.pull f.high

def item (w) (r : f.changes w) : f.values.X w :=
  bead (N := AtThree.last f.target) (x := (theta 0).pt)
    (b := bd r.source (f.meaning w r.target)) r.cell

def lifted : Step f.wire.next (free U.next f.changes) f.high :=
  ⟨extension f.values f.item,(free_extension f.values f.item).1⟩

def raisedBase : Moving (raise 0) f.wire.next (Band.last f.changes)
    (AtThree.middle f.target) :=
  Moving.seed _ f.lifted

def raisedRows : Moving (raise 1) (onObjects f.obj).next (vertical f.changes)
    (AtThree.first f.target) :=
  f.raisedBase.step (p := f.wire) (by decide)

def raisedWords : Moving (raise 2) (FaceMap.ident _) (two f.changes)
    (AtThree.all f.target) :=
  f.raisedRows.step (p := onObjects f.obj) (by decide)

abbrev ordinary := Moving.onRaised f.label₃ f.raisedWords

abbrev baseLayer := (AtThree.middle f.target).atShape ((Reduction.top 0).i.obj (theta 0).pt)

def restrict (i : Bool) : Step f.wire.next (free U.next f.changes) f.baseLayer :=
  f.lifted.seq ((AtThree.middle f.target).pull ((front i 0).val (theta 0).pt)
    (Thicken.embedded i 0 _))

def readSubst (s : Subst f.changes f.letters) :
    Step f.wire.next (free U.next f.changes) f.baseLayer :=
  (s.baseMap.atShape (theta 0).pt).seq (f.baseMap.atShape (theta 0).pt)

theorem first (w) (r : f.changes w) :
    (f.restrict false).val w (includeGen U.next r) =
      (f.readSubst (Change.sourceMap f.types)).val w (includeGen U.next r) :=
  Native.String.source (N := AtThree.last f.target) (x := (theta 0).pt)
    (b := bd r.source (f.meaning w r.target)) (by decide) r.cell

theorem last (w) (r : f.changes w) :
    (f.restrict true).val w (includeGen U.next r) =
      (f.readSubst (Change.targetMap f.types)).val w (includeGen U.next r) :=
  Native.String.target (N := AtThree.last f.target) (x := (theta 0).pt)
    (b := bd r.source (f.meaning w r.target)) (by decide) r.cell

end StrictSide

end Comparison

end
end WeakUnits.Cells.Plane
