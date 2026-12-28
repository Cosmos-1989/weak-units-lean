module
public import WeakUnits.StrictUnitTriangles

@[expose] public section

/-! # Evaluating both endomorphisms in Definition 7.1 using the strict product -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Pasting.Translation (Test)
open Labels.Arrays (WeakAt)
variable {x : A.X a} {p : U.layer.X (bd x x)}

open Pasting (HEquiv)
open Pasting.Translation (evaluate test_iff flip)
open Pasting.Coordinates (joint)

structure Binary (h : d < w) (U : Tower w A.next n) (a : B) : Prop extends Diagram h U a where
  comparison : ∀ (x y z : A.X a) (t : (theta n).Obj),
    HEquiv (joint (((fst x y z).action ()).val t) (((snd x y z).action ()).val t))

theorem realized (r : U.Recursive) (c : Closed h U.marks a) : Binary h U a :=
  ⟨diagram r c,fun x y z => realization (homs x y) (homs y z) r r ()⟩

def lambda (D : Binary h U a) (p : U.layer.X (bd x x)) (y : A.X a) (t : (theta n).Obj) :
    Pasting.Map ((U.real (bd x y)).obj t) ((U.real (bd x y)).obj t) :=
  (evaluate (D.comparison x x y t) (visit p t)).thenMap (((D.out x x y).action ()).val t)

def rho (D : Binary h U a) (p : U.layer.X (bd x x)) (y : A.X a) (t : (theta n).Obj) :
    Pasting.Map ((U.real (bd y x)).obj t) ((U.real (bd y x)).obj t) :=
  (evaluate (flip (D.comparison y x x t)) (visit p t)).thenMap (((D.out y x x).action ()).val t)

/-- Definition 7.1 on cells, using the comparison from the realized strict
product and the realized composition functor. -/
structure WeakUnit (D : Binary h U a) (p : U.layer.X (bd x x)) : Prop where
  idem : equivalent U (bd x x) (U.layer.op (high h x x x) p p) p
  left : ∀ (y : A.X a) (t : (theta n).Obj), HEquiv (lambda D p y t)
  right : ∀ (y : A.X a) (t : (theta n).Obj), HEquiv (rho D p y t)

theorem tests (D : Binary h U a) (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ TranslationUnit D.toDiagram p := by
  have l (y : A.X a) (t : (theta n).Obj) :=
    test_iff (D.comparison x x y t) (((D.out x x y).action ()).val t) (visit p t)
  have m (y : A.X a) (t : (theta n).Obj) :=
    test_iff (flip (D.comparison y x x t)) (((D.out y x x).action ()).val t) (visit p t)
  exact ⟨fun b => ⟨b.idem,fun y t => (l y t).mpr (b.left y t),
    fun y t => (m y t).mpr (b.right y t)⟩,
    fun b => ⟨b.idem,fun y t => (l y t).mp (b.left y t),fun y t => (m y t).mp (b.right y t)⟩⟩

theorem unit_test (r : U.Recursive) (c : Closed h U.marks a)
    (D : Binary h U a) (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ WeakAt (N := U.system) (h := h) (U := (step h A U).marks) c (name U p) :=
  (tests D p).trans (translation_unit_iff r c D.toDiagram p)

end
end WeakUnits.Cells.Native.Tower.Tensor
