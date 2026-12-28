module
public import Geometry.KanBoundaryTheorem

@[expose] public section

/-! # Lemma 6.1 in dimension four and the equivalent spherical hypothesis -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {n : ℕ} {N : SetPre (theta n)} {T : Full (theta (n+1))}
  (a : simplicial N.const ⟶ res (Reduction.top n).i ⋙ T)

theorem lemma_6_1 {B : SetPre (theta 3)} {X : Full (theta 4)}
    (a : simplicial B.const ⟶ res (Reduction.top 3).i ⋙ X)
    (s : PresentationByCategory B) (k : Complete X) : Conclusion a :=
  fixed_boundary a s ((SegalSpace.local_iff _ _).mpr ((complete_iff _).mp k).fibrant)

theorem with_spheres (s : PresentationByCategory N)
    (k : SegalSpace.Local (Support.thetaSystem (n+1)) T) (h : atTop Small.Spherical T) :
    Components a :=
  (fixed_boundary a s k).truncated ((top_characterization k.1 Small.zero_spheres).mpr h)

theorem with_mapping_tests (s : PresentationByCategory N)
    (k : SegalSpace.Local (Support.thetaSystem (n+1)) T) (h : atTop Small.OnMaps T) :
    Components a :=
  (fixed_boundary a s k).truncated ((top_characterization k.1 Small.maps_test).mpr h)

theorem prescribed {B : SetPre (theta 3)} {X : Full (theta 4)}
    (a : simplicial B.const ⟶ res (Reduction.top 3).i ⋙ X)
    (s : PresentationByCategory B) (k : Complete X) (t : Sites.Truncated X) :
    ∃ D : SetPre (theta 4), Nonempty (PresentationByCategory D) ∧
      ∃ (j : SetIso B (D.pull (Reduction.top 3).i))
        (q : fixedBoundary a ⟶ simplicial D.const) (v : fixedBoundary a ⟶ X),
        SegalSpace.Local (Support.thetaSystem 4) (fixedBoundary a) ∧
        pointwise _ q ∧ (∀ i, Small.Trivial (q.app i)) ∧
        (∃ e : simplicial B.const ≅ res (Reduction.top 3).i ⋙ fixedBoundary a,
          e.hom ≫ (res (Reduction.top 3).i).whiskerLeft v = a) ∧
        ∀ p : TopPair B, Nonempty (π₀ (complex a p : SSet) ≃ TopPair.Cells D j p) := by
  have l := lemma_6_1 a s k
  have r := l.truncated t
  obtain ⟨j,h⟩ := r.fibres
  exact ⟨_,r.strict,j,quotient _,(labelling a).ambient,l.segal,r.weak,r.trivial,l.lower,h⟩

end
end WeakUnits.Geometry.Sites.Skeleton
