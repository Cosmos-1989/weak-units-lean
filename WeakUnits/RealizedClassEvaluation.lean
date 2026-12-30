module
public import WeakUnits.RealizedClassProducts

@[expose] public section

/-! # Realized composition evaluated on the original cells -/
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

open Labels.Arrays (table binAt incoming outgoing)

theorem evaluate {C : Cat} {W X Y Z : Pre C} {p : Transform W X} {q : Transform W Y}
    {b : Transform W Z} {m : Transform (X.prod Y) Z}
    (t : C.Obj) (d : Same ((p.pair q).thenMap m) b)
    {x : (X.obj t).obj 0} {y : (Y.obj t).obj 0} {z : (Z.obj t).obj 0} (w : (W.obj t).obj 0)
    (l : (p.val t).app w = x) (r : (q.val t).app w = y) (c : (b.val t).app w = z) :
    operation (m.val t) ((X.obj t).cls x) ((Y.obj t).cls y) = (Z.obj t).cls z := by
  subst x y z
  exact (Rect.Direct.component (p := (p.pair q).thenMap m) (q := b) d t).vertices w

include r

theorem product_arrow (u : U.layer.X (bd i j)) (v : U.layer.X (bd j k)) :
    product D (arrow U u) (arrow U v) = arrow U (U.layer.op (high h i j k) u v) := by
  let c := closed r.tail D
  let M := table h c
  obtain ⟨l,b⟩ := incoming h c (x := i) (y := j) (z := k) (name U u) (name U v)
  have a := (outgoing h c (x := i) (y := j) (z := k) (name U u) (name U v)).trans
    (congrArg (Labels.entry U.marks) (named_product (R := U) (high h i j k) u v))
  exact evaluate (p := M.fst i j k) (q := M.snd i j k) (b := M.out i j k)
    (m := multiply D i j k) (theta n).pt (triangle_class D r.tail i j k)
    (binAt (D := U.marks) (x := i) (y := j) (z := k) (name U u) (name U v)) l b a

theorem equal (u v : U.layer.X (bd i j)) :
    arrow U u = arrow U v ↔ equivalent U (bd i j) u v := classes r.tail _ _ _

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
