module
public import Geometry.NerveOfDisjointUnion
public import WeakUnits.PositiveStrictFunctors

@[expose] public section

/-! # Full faithfulness of the nonunital nerve with values in simplicial presheaves -/
namespace WeakUnits.Geometry.Disjoint
open CategoryTheory Opposite Categories Cells.Native
open Sites Theta Theta.Site Theta.Positive
open scoped Simplicial
noncomputable section
variable {n : ℕ} {J : Theta.Cat} {W : Wide J} {P Q : Positive.Space W}
def naturalMaps : Mor P Q ≃ (positive P ⟶ positive Q) where
  toFun := positiveMap
  invFun u := {
    val := fun x => extract (u.app (op x))
    natural := by
      intro x y k f h s
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (u.naturality (posOp f h)) (op ⦋k⦌)) s }
  left_inv _ := Mor.ext fun _ _ _ => rfl
  right_inv _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def nerveEmbedding (n : ℕ) : (positiveNerve n).FullyFaithful where
  preimage {X Y} u := Decoding.decode (X := X.val) (Y := Y.val) (naturalMaps.symm u)
  map_preimage {X Y} u := by
    let v : Mor (Union.Raw.nerve X.val) (Union.Raw.nerve Y.val) := naturalMaps.symm u
    change positiveMap (Decoding.encode (Decoding.decode v)) = u
    exact (congrArg positiveMap (Decoding.encode_decode v)).trans
      ((naturalMaps (P := Union.Raw.nerve X.val) (Q := Union.Raw.nerve Y.val)).apply_symm_apply u)
  preimage_map {X Y} p := by
    let q : Union.Raw.Map X.val Y.val := p
    let E := naturalMaps (P := Union.Raw.nerve X.val) (Q := Union.Raw.nerve Y.val)
    exact (congrArg (Decoding.decode (X := X.val) (Y := Y.val))
      (E.symm_apply_apply (Decoding.encode q))).trans (Decoding.decode_encode q)

end
end WeakUnits.Geometry.Disjoint
