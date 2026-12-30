module
public import Geometry.IteratedIsoClasses

@[expose] public section

/-! # An object of the ordinary truncation is exactly a global point of the degree-zero object -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
open Spine Ends
variable {A : Rows (n+1)} (h : Inner A)

def basePoint : (star n).obj.obj (op (show Axis n from zero n)) := fun i => Fin.elim0 i

theorem point_bijective : Function.Bijective (Ends.point h) := by
  constructor
  · intro x y e
    exact (h.zero (zero n)).injective (ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun q => q.hom) e) (op (show Axis n from zero n))) basePoint)
  intro p
  refine ⟨p.hom.app (op (show Axis n from zero n)) basePoint,?_⟩
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro u
  let r : op (show Axis n from zero n) ⟶ i := Quiver.Hom.op (Op.drop (n := n) i.unop)
  have k := ConcreteCategory.congr_hom (p.hom.naturality r) basePoint
  have t : (star n).obj.map r basePoint = u := funext fun j => Fin.elim0 j
  exact k.symm.trans (congrArg (p.hom.app i) t)

namespace Level
variable (L : Level n) (X : L.Stage)

def globalPoints : L.ordinary X ≃ (L.one ⟶ X.obj.obj (op ⦋0⦌)) :=
  (show L.ordinary X ≃ vertices (Z (L.encode.obj X).obj) from
    ⟨fun x => x.val,fun x => ⟨x⟩,fun _ => rfl,fun _ => rfl⟩).trans
      ((Equiv.ofBijective _ (point_bijective (L.inside X))).trans
        ((Functor.FullyFaithful.ofFullyFaithful L.view.strictInv).homEquiv.trans (Iso.homCongr (Iso.refl _) (L.atDegree X 0))))

theorem globalPoints_apply (x : L.ordinary X) :
    L.globalPoints X x = L.point X x := by
  exact Category.id_comp (L.point X x)

end Level

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
