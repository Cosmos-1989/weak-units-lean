module
public import WeakUnits.IntrinsicDKTheorem
public import WeakUnits.AutomaticFourUnits

@[expose] public section

/-! # Composition of components of the realized hom objects -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open RealizedProduct (Same)
open Pasting.Translation (on_equal on_equal')
variable (r : (step h A U).Recursive) {i j k l : A.X a}

namespace Classes

abbrev Arrows (U : Tower w A.next n) (i j : A.X a) := (spaceAt U i j).components

def operation {X Y Z : Pasting.Simp} (f : Pasting.Map (Theta.times X Y) Z)
    (u : X.components) (v : Y.components) : Z.components :=
  Quotient.liftOn₂ u v (fun x y => Z.cls (f.app (x,y))) fun _ _ _ _ s t =>
    (on_equal _ f (Quotient.sound s)).trans (on_equal' _ f (Quotient.sound t))

def product (u : Arrows U i j) (v : Arrows U j k) : Arrows U i k :=
  operation ((multiply D i j k).val (theta n).pt) u v

def arrow (U : Tower w A.next n) (u : U.layer.X (bd i j)) : Arrows U i j :=
  (spaceAt U i j).cls (vertex U u)

theorem onto (U : Tower w A.next n) (i j : A.X a) :
    Function.Surjective (arrow U (i := i) (j := j)) := by
  intro v
  refine Quotient.inductionOn v fun w => ?_
  obtain ⟨u,b⟩ := Labels.covers_point U.marks (bd i j) w
  exact ⟨read U u,(congrArg (fun t => (spaceAt U i j).cls (Labels.entry U.marks t))
    (name_read u)).trans b⟩

include r in
theorem assoc (u : Arrows U i j) (v : Arrows U j k) (w : Arrows U k l) :
    product D (product D u v) w = product D u (product D v w) := by
  refine Quotient.inductionOn u fun x => Quotient.inductionOn v fun y =>
    Quotient.inductionOn w fun z => ?_
  exact (Rect.Direct.component (p := leftAssociated D i j k l) (q := rightAssociated D i j k l)
    (associative D r.tail i j k l) (theta n).pt).vertices ((x,y),z)

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
