module
public import WeakUnits.AssembledCompletionAction

@[expose] public section

/-! # Detection in each completed hom and in the complete enriched realization -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Outer (CompleteSegal ob)
open Outer.DK (Dense onHom onHomAt sends)
open Pasting (Homotopic HEquiv)
variable {A B : Category n} {X Y : Pre (theta (n+1))}
namespace Comparison
variable (p : Comparison A X) (q : Comparison B Y) (F : Functor A B)
    (g : Transform X Y) (h : p.map.thenMap g = (onFunctor F).send.thenMap q.map)
include h
theorem hom_natural (x y : A.O) (t : (theta n).Obj) :
    Homotopic (((p.compare x y).val t).thenMap ((onPairs p q F g h x y).val t))
      (((F.arr x y).send.val t).thenMap ((q.compare (F.obj x) (F.obj y)).val t)) :=
  (Homotopic.of_eq (congrArg (fun v => ((compareHom A x y).val t).thenMap v)
    (square p q F g h x y t))).trans
      ((natural F x y t).post ((q.passage (F.obj x) (F.obj y)).val t))

theorem local_criterion (x y : A.O) :
    Pointwise (onPairs p q F g h x y) ↔ (F.arr x y).read.DK := by
  rw [← (F.arr x y).criterion]
  constructor
  · intro w t
    exact HEquiv.cancel_right (q.correct (F.obj x) (F.obj y) t)
      (HEquiv.transport (hom_natural p q F g h x y t) ((p.correct x y t).comp (w t)))
  intro w t
  exact HEquiv.cancel_left (p.correct x y t)
    (HEquiv.transport (hom_natural p q F g h x y t).symm
      ((w t).comp (q.correct (F.obj x) (F.obj y) t)))

theorem global_criterion : Pointwise g ↔ F.DK := by
  rw [← detects F,← (onFunctor F).criterion]
  constructor
  · intro w t
    have s := congrArg (fun v => Transform.val v t) h
    exact HEquiv.cancel_right (q.equiv t) ((congrArg HEquiv s).mp ((p.equiv t).comp (w t)))
  intro w t
  have s := congrArg (fun v => Transform.val v t) h
  exact HEquiv.cancel_left (p.equiv t) ((congrArg HEquiv s).mpr ((w t).comp (q.equiv t)))

end Comparison
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
