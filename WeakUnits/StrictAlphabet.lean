module
public import WeakUnits.ThreeLayerReadout
public import WeakUnits.ComparisonByReplacements

@[expose] public section

/-! # Interpreting the alphabet of all strict two-cells along a map of wires -/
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

/-- A map in degrees zero and one together with the given pure comparison.
    The lower source need not be free. -/
structure StrictSide (U : Layer (objects O).next) (R : Pre (siteCat 4)) where
  target : Four.{0}
  obj : O → target.O
  wire : Step (onObjects obj).next U target.one
  label : AtThree.FullLabels target R

namespace StrictSide
variable (f : StrictSide U R)

abbrev letters (w : U.Ends) := f.target.two.X (f.wire.next.map w)
abbrev label₃ := truncate f.label
abbrev level₂ := f.wire.next.pull f.target.two

def evaluate : Step f.wire.next (free U.next f.letters) f.target.two :=
  ⟨extension f.level₂ (fun _ => id),(free_extension f.level₂ (G := f.letters) (fun _ => id)).1⟩

abbrev meaning (w) (s : Terms f.letters w) := f.evaluate.val w s

def types : Choices f.letters :=
  fun w a t => f.target.three.X (bd a (f.meaning w t))

abbrev changes := Change f.types

def baseMap : Moving (Reduction.top 0).i f.wire.next (Band.last f.letters)
    (AtThree.middle f.target) :=
  Moving.seed _ ⟨fun w t => point (AtThree.last f.target) (f.meaning w t),by
    intro i a b c p x y
    exact Native.String.ext (fun _ _ => f.evaluate.mult p x y) (fun j => Fin.elim0 j)⟩

def rows : Moving (Reduction.top 1).i (onObjects f.obj).next (vertical f.letters)
    (AtThree.first f.target) :=
  f.baseMap.step (p := f.wire) (by decide)

def words : Moving (Reduction.top 2).i (FaceMap.ident _) (two f.letters)
    (AtThree.all f.target) :=
  f.rows.step (p := onObjects f.obj) (by decide)

abbrev read := Moving.onBase f.label₃ f.words

def images : Scene f.letters (Presents.lower₂ R) 0 where
  val s _ := f.read.app s
  natural g s _ := f.read.natural g s

end StrictSide

end Comparison

end
end WeakUnits.Cells.Plane
