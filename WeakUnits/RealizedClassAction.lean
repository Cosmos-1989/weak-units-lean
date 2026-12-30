module
public import WeakUnits.RealizedOrdinaryIsomorphisms

@[expose] public section

/-! # Strict maps on the ordinary categories of realized hom components -/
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
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {f : FaceMap S T} {F : Step f A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : (Strict.step (h := h) F p).Marked)
    (s : (step h A' V).Recursive) (E : Binary h V (f.map a))

section
variable (b : p.Marked)

def action : Arrows U i j → Arrows V (F.val a i) (F.val a j) :=
  ((b.action (bd i j)).val (theta n).pt).components

theorem action_arrow (u : U.layer.X (bd i j)) :
    action b (arrow U u) = arrow V (image p u) :=
  congrArg (spaceAt V _ _).cls (image_vertex b u)

include r s in
theorem action_product (u : Arrows U i j) (v : Arrows U j k) :
    action b (product D u v) = product E (action b u) (action b v) := by
  refine Quotient.inductionOn u fun x => Quotient.inductionOn v fun c => ?_
  have w := b
  exact (Rect.Direct.component (p := (multiply D i j k).thenMap (w.action (bd i k)))
    (q := (mapPair w i j k).thenMap (multiply E (F.val a i) (F.val a j) (F.val a k)))
    (multiplication_natural D r.tail w s.tail E i j k) (theta n).pt).vertices (x,c)

end

theorem action_identity (i : A.X a) :
    action (Strict.inner e) (identity D r i) = identity E s (F.val a i) := by
  unfold identity
  rw [action_arrow]
  apply (is_unit E s _).mpr
  have c := (Strict.marked_cells r s _).mp e
  exact c.1 a i _ ((weak_iff r D _).mp (all_weak r D i).choose_spec)

def functor : Ordinary.Fun (category D r) (category E s) where
  obj := F.val a
  map := action (Strict.inner e)
  one := action_identity D r e s E
  mul := action_product D r s E (Strict.inner e)

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
