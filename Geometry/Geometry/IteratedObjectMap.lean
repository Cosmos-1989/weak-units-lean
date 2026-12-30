module
public import Geometry.IteratedPoints

@[expose] public section

/-! # The ordinary functor uses the degree-zero transformation on global elements -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
open Spine Ends
theorem point_action {A B : Models (n+1)} (f : A ⟶ B) (x : OrdinaryShadow.shadow A) :
    Ends.point (inner A.property) x.val ≫
        (Ends.transform (inner A.property) (inner B.property) f.hom).app (op ⦋0⦌) =
      Ends.point (inner B.property) ((OrdinaryShadow.action f).obj x).val := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro u
  let r : op (show Axis n from zero n) ⟶ i := Quiver.Hom.op (Op.drop (n := n) i.unop)
  exact ConcreteCategory.congr_hom
    ((((layers n).map f.hom).app (op ⦋0⦌)).naturality r) x.val

namespace Level
variable (L : Level n) {X Y : L.Stage} (f : X ⟶ Y) (x : L.ordinary X)

theorem point_natural :
    L.point X x ≫ f.hom.app (op ⦋0⦌) = L.point Y ((L.truncation f).obj x) := by
  have p := congrArg L.view.strictInv.map (point_action (L.encode.map f) x)
  rw [Functor.map_comp] at p
  unfold Level.point
  rw [Category.assoc,← L.row_square f 0,← Category.assoc,p]
  rfl

theorem global_natural :
    L.globalPoints X x ≫ f.hom.app (op ⦋0⦌) =
      L.globalPoints Y ((L.truncation f).obj x) := by
  rw [globalPoints_apply,globalPoints_apply,point_natural]

end Level

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
