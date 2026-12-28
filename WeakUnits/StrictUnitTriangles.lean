module
public import WeakUnits.FunctorDiagram
public import WeakUnits.CompositionTriangles

@[expose] public section

/-! # Transport between strict-product witnesses and the realized nerve definition -/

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

theorem test_transform {X Y P Q : Pre (theta n)}
    {f : Transform X Y} (e : Pointwise f) {p : Transform Y P} {q r : Transform Y Q}
    {p' : Transform X P} {q' r' : Transform X Q} (l : f.thenMap p = p')
    (m : f.thenMap q = q') (o : f.thenMap r = r') (t : (theta n).Obj) (u : (P.obj t).obj 0) :
    Test (p'.val t) (q'.val t) (r'.val t) u ↔ Test (p.val t) (q.val t) (r.val t) u := by
  subst p' q' r'
  exact Test.pullback (e t)

theorem idem_iff (r : U.Recursive) (h : d < w) (p : U.layer.X (bd x x)) :
    equivalent U (bd x x) (U.layer.op (high h x x x) p p) p ↔
      Labels.ClassOf U.marks _ (Labels.Arrays.mul (N := U.system) (x := x) (y := x)
        (z := x) h (name U p) (name U p)) (name U p) := by
  refine (classes r _ _ p).symm.trans ?_
  exact iff_of_eq (congrArg (fun v => Labels.ClassOf U.marks _ v (name U p))
    (named_product (R := U) (high h x x x) p p).symm)

theorem translation_unit_iff (r : U.Recursive) (c : Closed h U.marks a)
    (D : Diagram h U a) (p : U.layer.X (bd x x)) :
    TranslationUnit D p ↔
      WeakAt (N := U.system) (h := h) (U := (step h A U).marks) c (name U p) := by
  have l (y : A.X a) (t : (theta n).Obj) :=
    test_transform (triangle_equiv r x x y c) (triangle_fst r c x x y) (triangle_snd r c x x y)
      (triangle_out r c x x y) t (visit p t)
  have m (y : A.X a) (t : (theta n).Obj) :=
    test_transform (triangle_equiv r y x x c) (triangle_snd r c y x x) (triangle_fst r c y x x)
      (triangle_out r c y x x) t (visit p t)
  exact ⟨fun b => ⟨(idem_iff r h p).mp b.idem,fun y t => (l y t).mp (b.left y t),
    fun y t => (m y t).mp (b.right y t)⟩,
    fun b => ⟨(idem_iff r h p).mpr b.idem,fun y t => (l y t).mpr (b.left y t),
      fun y t => (m y t).mpr (b.right y t)⟩⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
