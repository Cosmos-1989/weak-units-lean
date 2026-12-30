module
public import Geometry.IteratedRowRecovery

@[expose] public section

/-! # The rows obtained from the array description are naturally isomorphic to the given rows -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
def readBack : L.Stage ⥤ SimplicialObject L.Obj :=
  L.reconstructed ⋙ post L.view.strictInv

theorem back_original : L.original ⋙ post L.view.strictInv = L.condition.ι := by
  have e : L.view ⋙ L.view.strictInv = 𝟭 L.Obj := L.view.asIsomorphism.unit_eq.symm
  change L.condition.ι ⋙ post (L.view ⋙ L.view.strictInv) = _
  rw [e]
  rfl

def rowsIso : L.readBack ≅ L.condition.ι :=
  Functor.isoWhiskerRight L.simplicialIso (post L.view.strictInv) ≪≫
    eqToIso L.back_original

abbrev inside (X : L.Stage) := inner (L.encode.obj X).property

def atDegree (X : L.Stage) (m : ℕ) :
    L.view.strictInv.obj (Ends.row (L.inside X) m) ≅ X.obj.obj (op ⦋m⦌) :=
  (L.rowsIso.app X).app (op ⦋m⦌)

theorem row_square (f : X ⟶ Y) (m : ℕ) :
    L.view.strictInv.map ((Ends.transform (L.inside X) (L.inside Y)
      (L.encode.map f).hom).app (op ⦋m⦌)) ≫ (L.atDegree Y m).hom =
    (L.atDegree X m).hom ≫ f.hom.app (op ⦋m⦌) :=
  NatTrans.congr_app (L.rowsIso.hom.naturality f) (op ⦋m⦌)

theorem operators (X : L.Stage) {i j : ℕ} (u : ⦋i⦌ ⟶ ⦋j⦌) :
    L.view.strictInv.map ((Spine.nested (L.inside X)).map u.op) ≫ (L.atDegree X i).hom =
      (L.atDegree X j).hom ≫ X.obj.map u.op :=
  (L.rowsIso.app X).hom.naturality u.op

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
