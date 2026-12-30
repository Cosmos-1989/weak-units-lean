module
public import Geometry.LabelsOfMaps

@[expose] public section

/-! # Equivalent tests on the arrows of two diagrams with universal labels -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
universe u v
variable {n : ℕ} {J : Type u} [Category.{v} J]
    {A : J ⥤ PositiveDiagram n} {X : J ⥤ Full (theta n)}

namespace Labels

theorem square {Y Z U V : Full (theta n)} (k : Fibrant Y) (l : Fibrant Z)
    (r : Fibrant U) (s : Fibrant V) {f : Y ⟶ Z} {g : U ⟶ V} {a : Y ⟶ U} {b : Z ⟶ V}
    (u : pointwise _ a) (v : pointwise _ b) (e : f ≫ b = a ≫ g) :
    pointwise _ f ↔ pointwise _ g := by
  rw [pointwise_fibrant _ k r] at u
  rw [pointwise_fibrant _ l s] at v
  rw [pointwise_fibrant _ k l,pointwise_fibrant _ r s]
  have d (x : (theta n).Obj) := congrArg (fun t => (readMap t).val x) e
  exact ⟨fun w x => Pasting.HEquiv.cancel_left (u x)
    ((congrArg Pasting.HEquiv (d x)).mp ((w x).comp (v x))),
    fun w x => Pasting.HEquiv.cancel_right (v x)
    ((congrArg Pasting.HEquiv (d x)).mpr ((u x).comp (w x)))⟩

variable (p : Labels A X)

theorem detects (w : p.Universal) {i j : J} (a : i ⟶ j) :
    pointwise _ ((A ⋙ realization n).map a) ↔ pointwise _ (X.map a) := by
  have u : Fibrant (obj (X.obj i)) := (full (allMarks (X.obj i))).1
  have v : Fibrant (obj (X.obj j)) := (full (allMarks (X.obj j))).1
  exact (square (fixed _) (fixed _) u v (p.test.mp w i) (p.test.mp w j)
    (p.induced.naturality a)).trans
      (square (p.fibrant i).1 (p.fibrant j).1 u v
        (local_unit _ (p.fibrant i)) (local_unit _ (p.fibrant j))
        ((right X).naturality a)).symm

end Labels
end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
