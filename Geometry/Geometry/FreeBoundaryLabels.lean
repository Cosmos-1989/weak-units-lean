module
public import Geometry.StrictSkeletonFormula

@[expose] public section

/-! # All vertex labellings of the free parallel pair and the converse top fibre criterion -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {n : ℕ} {N : SetPre (theta n)} {A : Full (theta (n+1))}

open Theta.Collapse

abbrev FreeLabel (A : Full (theta (n+1))) :=
  simplicial (UniversalPair.skeleton n).const ⟶ res (Reduction.top n).i ⋙ A

def pairs (A : Full (theta (n+1))) :
    FreeLabel A ≃ UniversalPair.Sides ((read A).level 0) :=
  ((target (UniversalPair.skeleton n).const (res (Reduction.top n).i ⋙ A)).symm).trans
    (show UniversalPair.Label (read A) ≃ UniversalPair.Sides ((read A).level 0) from
      ⟨UniversalPair.value,UniversalPair.choose,UniversalPair.choose_value,UniversalPair.value_choose⟩)

def freeTest (A : Full (theta (n+1))) : Prop :=
  ∀ a : FreeLabel A, Small.ZeroType ((fixedBoundary a).obj (Prescribed.globe n))

theorem test_iff : Sites.Truncated A ↔ freeTest A := by
  obtain ⟨X,rfl⟩ := ranges A
  refine (zero_fixed (topRim n) (simplicial X)).trans ?_
  change (topRim n).ZeroFibres X ↔ _
  rw [UniversalPair.at_globe]
  constructor
  · intro t a
    obtain ⟨v,rfl⟩ :=
      (transformations (UniversalPair.skeleton n).const (X.pull (Reduction.top n).i)).surjective a
    exact zero_iso ((Prescribed.comparison v).app (Prescribed.globe n))
      ((Small.zero_iff _).mpr (t v))
  intro h v
  exact (Small.zero_iff _).mp
    (zero_iso ((Prescribed.comparison v).app (Prescribed.globe n)).symm (h (transform v)))

theorem components_iff (k : SegalSpace.Local (Support.thetaSystem (n+1)) A) :
    Sites.Truncated A ↔
      ∀ {B : SetPre (theta n)}, PresentationByCategory B →
      ∀ a : simplicial B.const ⟶ res (Reduction.top n).i ⋙ A, Components a :=
  ⟨fun t {_} s a => (fixed_boundary a s k).truncated t,
    fun h => test_iff.mpr fun a => (h (UniversalPair.presentation n) a).zero _⟩

end
end WeakUnits.Geometry.Sites.Skeleton
