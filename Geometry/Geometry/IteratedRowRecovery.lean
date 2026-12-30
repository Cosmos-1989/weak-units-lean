module
public import Geometry.IteratedTamsamaniStep

@[expose] public section

/-! # Recovering the simplicial object in the previous category, naturally in all its maps -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
def regroupIso (n : ℕ) : flatten n ⋙ layers n ≅ 𝟭 (Outer n) := by
  let A : Outer n ⥤ Index n ⥤ Type := Functor.uncurry
  let B : (Index n ⥤ Type) ⥤ Outer n := Functor.curry
  have u : A ⋙ (reorder n).functor ⋙ (reorder n).inverse ⋙ B = A ⋙ B :=
    congrArg (fun F => A ⋙ F ⋙ B) (reorder n).unit_eq.symm
  exact eqToIso u ≪≫ Functor.currying.unitIso.symm

def recoverRows (n : ℕ) : Models (n+1) ⥤ Nested n where
  obj X := Spine.nested (inner X.property)
  map f := Ends.transform _ _ f.hom
  map_id X := NatTrans.ext (funext fun p => ObjectProperty.hom_ext _
    (NatTrans.congr_app ((layers n).map_id X.obj) p))
  map_comp f g := NatTrans.ext (funext fun p => ObjectProperty.hom_ext _
    (NatTrans.congr_app ((layers n).map_comp f.hom g.hom) p))

namespace Level
variable (L : Level n)

def original := L.condition.ι ⋙ post L.view
def reconstructed := L.encode ⋙ recoverRows n

def underlyingIso :
    L.reconstructed ⋙ forget n ≅ L.original ⋙ forget n :=
  Functor.isoWhiskerLeft (L.original ⋙ forget n) (regroupIso n)

def simplicialIso : L.reconstructed ≅ L.original := by
  let F := (Functor.whiskeringRight L.Stage _ _).obj (forget n)
  have : (forget n).Full := by unfold forget; infer_instance
  have : (forget n).Faithful := by unfold forget; infer_instance
  exact F.preimageIso (X := L.reconstructed) (Y := L.original) L.underlyingIso

end Level

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
