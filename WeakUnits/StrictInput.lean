module
public import WeakUnits.MovingComposition
public import WeakUnits.StrictCoverage

@[expose] public section

/-! # The induced map of pure nerves from a strict map in dimensions zero through two -/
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

structure StrictInput (G : U.Ends → Type) (R : Pre (siteCat 4)) extends StrictSide U R where
  atTwo : Step wire.next (free U.next G) target.two

namespace StrictInput
variable (a : StrictInput G R)

def base : Moving (Reduction.top 0).i a.wire.next (Band.last G) (AtThree.middle a.target) :=
  Moving.seed _ ⟨fun w t => point (AtThree.last a.target) (a.atTwo.val w t),by
    intro i d e f p x y
    exact Native.String.ext (fun _ _ => a.atTwo.mult p x y) (fun j => Fin.elim0 j)⟩

def across : Moving (Reduction.top 1).i (onObjects a.obj).next (vertical G)
    (AtThree.first a.target) :=
  a.base.step (p := a.wire) (by decide)

def diagram : Moving (Reduction.top 2).i (FaceMap.ident _) (two G) (AtThree.all a.target) :=
  a.across.step (p := onObjects a.obj) (by decide)

abbrev map := Moving.onBase (truncate a.label) a.diagram

def scene : Scene G (Presents.lower₂ R) 0 where
  val t _ := a.map.app t
  natural g t _ := a.map.natural g t

def assign (w) (x : G w) : a.toStrictSide.letters w :=
  a.atTwo.val w (includeGen U.next x)

abbrev rename := Subst.rename a.assign

def composite : Step a.wire.next (free U.next G) a.toStrictSide.baseLayer :=
  (a.rename.baseMap.atShape (theta 0).pt).seq (a.toStrictSide.baseMap.atShape (theta 0).pt)

theorem base_after : Moving.After a.rename.baseMap a.toStrictSide.baseMap a.base := by
  have e : a.base.atShape (theta 0).pt = a.composite :=
    StrictSide.free_ext (fun _ _ => rfl)
  intro x w t
  cases x
  exact congrArg (fun u => Step.val u w t) e

theorem after : Moving.After a.rename.system a.toStrictSide.words a.diagram :=
  ((a.base_after.step (p := a.wire) (by decide)).step (p := onObjects a.obj) (by decide))

theorem agrees {X} (t : (pureNerve (two G)).obj X) :
    a.scene.val t trivial = a.toStrictSide.images.val (a.rename.nerve.app t) trivial :=
  a.after.onBase (truncate a.label) t

end StrictInput

end Comparison

end
end WeakUnits.Cells.Plane
