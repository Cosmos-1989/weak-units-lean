module
public import Geometry.EnrichedBoundaryMaps

@[expose] public section

/-! # Fixed boundaries, the strict four-category and the component projection -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary
noncomputable section
variable {B B' : (strict 3).Obj} {T U : Pre (theta 4)}
  (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
  (b : Transform (N (n := 3) B').const (U.pull (Reduction.top 3).i))
  (f : SegalFibrant (Support.thetaSystem 4) T) (k : (topRim 3).ZeroFibres T)
  (f' : SegalFibrant (Support.thetaSystem 4) U) (k' : (topRim 3).ZeroFibres U)
open Prescribed (apex piece classify globe)

variable {X : Full (theta 4)}
  (u : simplicial (N (n := 3) B).const ⟶ res (Reduction.top 3).i ⋙ X)

abbrev H := fixedBoundary u

/-- The equality at each vertex specifies the particular bijection.
Both endpoints are fixed before applying the component functor. -/
structure Result (A : (strict 4).Obj) (s : Low B A)
    (q : H u ⟶ simplicial (N (n := 4) A).const) : Prop where
  lower : ∃ i : simplicial (N (n := 3) B).const ≅ res (Reduction.top 3).i ⋙ H u,
    i.hom ≫ (res (Reduction.top 3).i).whiskerLeft (labelling u).ambient = u ∧
    i.hom ≫ (res (Reduction.top 3).i).whiskerLeft q = transform s.to.const
  weak : pointwise _ q
  trivial : ∀ x, Small.Trivial (q.app x)
  cells : ∀ p : Ends B, ∃ e : π₀ (complex u p.pair : SSet) ≃ Between s p,
    ∃ m : (complex u p.pair : SSet) ⟶ (H u).obj (globe 3),
      m ≫ (labelling u).ambient.app (globe 3) = (complex u p.pair).ι ∧
      ∀ t, (Globes.globular 4 4).read ((q.app (globe 3)).app (op ⦋0⦌)
        (m.app (op ⦋0⦌) t)) = (e (π₀.mk t)).val

theorem lemma_6_1 (l : SegalSpace.Local (Support.thetaSystem 4) X) :
    Conclusion u ∧ (Sites.Truncated X →
      ∃ A : (strict 4).Obj, ∃ s : Low B A, ∃ q : H u ⟶ simplicial (N (n := 4) A).const,
        Result u A s q) := by
  refine ⟨fixed_boundary u (.recognize _ ((density 3).strict B)) l,?_⟩
  intro h
  obtain ⟨Y,rfl⟩ := ranges X
  obtain ⟨v,rfl⟩ := (transformations (N (n := 3) B).const (Y.pull (Reduction.top 3).i)).surjective u
  have v₁ := (SegalSpace.local_iff _ _).mp l
  have v₂ := (zero_fixed (topRim 3) (simplicial Y)).mp h
  exact ⟨four v v₁ v₂,skeleton v v₁ v₂,projection v v₁ v₂,
    ⟨Prescribed.below v,Prescribed.below_ambient v,below v v₁ v₂⟩,weak v v₁ v₂,trivial v v₁ v₂,
    fun p => ⟨fibre v v₁ v₂ p,Prescribed.injection v p.pair,
      Prescribed.projection v p.pair,vertex v v₁ v₂ p⟩⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched
