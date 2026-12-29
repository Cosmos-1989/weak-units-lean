module
public import Geometry.SimplicialModelLifts

@[expose] public section

/-! # The simplicial pushout product for any choice of the pushout -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PushoutProduct
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L) (p : X ⟶ Y)
open SSet.modelCategoryQuillen
open WeakUnits.Geometry.Sites.Recognition (acyclic model)
variable (P : Presented I)

theorem commutes :
    tensorMap u (𝟙 K) ≫ tensorMap (𝟙 B) i = tensorMap (𝟙 A) i ≫ tensorMap u (𝟙 L) := rfl

variable {Z : Full I} {a : tensor B K ⟶ Z} {b : tensor A L ⟶ Z}
  (w : IsPushout (tensorMap u (𝟙 K)) (tensorMap (𝟙 A) i) a b)

include w in
theorem agree (h : Mono u) (k : Mono i) :
    w.desc _ _ (commutes u i) =
      (w.isoIsPushout _ _ (push u i h k)).hom ≫ corner u i := by
  apply w.hom_ext
  · rw [w.inl_desc,← Category.assoc,w.inl_isoIsPushout_hom,edge_eq]
  rw [w.inr_desc,← Category.assoc,w.inr_isoIsPushout_hom,side_eq]

include w in
theorem product : letI := model P
    Cofibration u → Mono i → Cofibration (w.desc _ _ (commutes u i)) ∧
      ((WeakEquivalence u ∨ Small.weak i) → WeakEquivalence (w.desc _ _ (commutes u i))) := by
  let := model P
  intro c k
  have h := (Recognition.left P _).mp c
  rw [agree u i w h k]
  have l : Mono (corner u i) := monic u i
  refine ⟨(Recognition.left P _).mpr (by infer_instance),fun e => ?_⟩
  have v : WeakEquivalence (corner u i) := by
    apply (Recognition.equivalences P _).mpr
    rcases e with j | j
    · exact left u i P h k ((Recognition.equivalences P _).mp j)
    exact right u i P k j
  infer_instance

end PushoutProduct
end
end WeakUnits.Geometry.Sites
