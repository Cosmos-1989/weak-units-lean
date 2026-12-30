module
public import Geometry.EnrichedSkeletonNaturality
public import Geometry.HomotopyPushouts
public import Geometry.KanQuillenModel
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

@[expose] public section

/-! # Mapping out of a presheaf preserves pullbacks and injective fibrations -/
namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
open HomotopicalAlgebra SSet.modelCategoryQuillen
noncomputable section
variable {C D : Theta.Cat} {A B X Y : Full C} {K L : SSet.{0}}
    {i : Theta.Fun D C} (F : Full C)

theorem post_square {p : A ⟶ B} {q : A ⟶ X} {r : B ⟶ Y} {s : X ⟶ Y}
    (w : IsPullback p q r s) :
    IsPullback (post F p) (post F q) (post F r) (post F s) := by
  apply IsPullback.mk'
  · rw [post_comp,w.w,post_comp]
  · intro M u v h k
    apply (represent F A M).injective
    exact w.hom_ext (congrArg (represent F B M) h) (congrArg (represent F X M) k)
  intro M u v h
  have e := congrArg (represent F Y M) h
  rw [postcompose,postcompose] at e
  let l := w.lift (represent F B M u) (represent F X M v) e
  refine ⟨(represent F A M).symm l,(represent F B M).injective ?_,(represent F X M).injective ?_⟩
  · rw [postcompose,Equiv.apply_symm_apply]
    exact w.lift_fst _ _ _
  rw [postcompose,Equiv.apply_symm_apply]
  exact w.lift_snd _ _ _

open MonoidalCategory in
theorem tensor_anodyne (u : K ⟶ L) (k : Small.Anodyne u) :
    tests C (tensorMap (𝟙 F) u) := by
  have h : SSet.anodyneExtensions u := KanQuillen.anodyne.symm ▸ k
  have a (x) : Small.Anodyne ((tensorMap (𝟙 F) u).app x) := by
    rw [← KanQuillen.anodyne]
    simp only [tensorMap,NatTrans.id_app,id_tensorHom]
    exact h.whiskerLeft _
  exact ⟨(NatTrans.mono_iff_mono_app _).mpr (fun x => (a x).1),fun x => (a x).2⟩

theorem post_fibration {p : X ⟶ Y} (k : (tests C).rlp p) : Fibration (post F p) := by
  apply (KanQuillen.acyclic_lifting _).mpr
  intro K L u a
  have t := k _ (tensor_anodyne F u a)
  constructor
  intro g f e
  have w : CommSq (represent F X K g) (tensorMap (𝟙 F) u) p (represent F Y L f) :=
    ⟨congrArg (represent F Y K) e.w⟩
  refine ⟨⟨(represent F X L).symm w.lift,(represent F X K).injective ?_,
    (represent F Y L).injective ?_⟩⟩
  · rw [parameter,Equiv.apply_symm_apply,w.fac_left]
  rw [postcompose,Equiv.apply_symm_apply,w.fac_right]

end
end WeakUnits.Geometry.Sites.Skeleton
