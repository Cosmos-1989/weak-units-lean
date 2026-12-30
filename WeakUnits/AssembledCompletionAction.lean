module
public import WeakUnits.AssembledCompletion

@[expose] public section

/-! # Transport the enriched hom square along a map between completed realizations -/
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
theorem commutes (x : A.O) : sends g (p.point x) = q.point (F.obj x) :=
  (SmallObject.apply_eq h (named A x)).trans (congrArg (sends q.map) (named_natural F x))

def onPairs (x y : A.O) : Transform (p.targetHom x y) (q.targetHom (F.obj x) (F.obj y)) :=
  onHomAt g (commutes p q F g h x) (commutes p q F g h y)

theorem square (x y : A.O) (t : (theta n).Obj) :
    ((p.passage x y).val t).thenMap ((onPairs p q F g h x y).val t) =
    ((homAction F x y).val t).thenMap ((q.passage (F.obj x) (F.obj y)).val t) := by
  rw [action_formula]
  apply Pasting.Map.ext
  intro m v
  exact Subtype.ext (SmallObject.apply_eq h v.val)

end Comparison
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
