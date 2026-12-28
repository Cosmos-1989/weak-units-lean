module
public import Geometry.SkeletonMappingFormula
public import WeakUnits.UniversalPairTest
public import WeakUnits.CodiscreteNerve
public import WeakUnits.CoskeletonSegal
public import WeakUnits.LowerGlobes

@[expose] public section

/-! # The lower category of each shape and the Segal cospan defining prescribed boundaries -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {n : ℕ} {N : SetPre (theta n)} {A : Full (theta (n+1))}

def lowerNerve (z : (theta (n+1)).Obj) :=
  (yo (C := theta (n+1)) z).pull (Reduction.top n).i

def lowerCategory (z : (theta (n+1)).Obj) : PresentationByCategory (lowerNerve z) :=
  Theta.Strings.Representable.skeleton z

def atSkeleton (z : (theta (n+1)).Obj) (T : Full (theta n)) :
    ((ran (Reduction.top n).i).obj T).obj (op z) ≅
      Mapping (simplicial (lowerNerve z).const) T :=
  atShape z (counit (Reduction.top n).i T)

def strictExtension (N : SetPre (theta n)) :
    (ran (Reduction.top n).i).obj (simplicial N.const) ≅
      simplicial (UniversalPair.codiscrete N).const :=
  (lowerComparison (thetaBasis n) (Reduction.inclusion n) N.const).symm

theorem segal_extension (s : PresentationByCategory N) :
    SegalSpace.Local (Support.thetaSystem (n+1))
      ((ran (Reduction.top n).i).obj (simplicial N.const)) :=
  local_iso (strictExtension N).symm
    ((SegalSpace.local_iff _ _).mpr (DiscreteTarget.segal (UniversalPair.strict s.strict)))

theorem segal_cospan (s : PresentationByCategory N)
    (k : SegalSpace.Local (Support.thetaSystem (n+1)) A) :
    SegalSpace.Local (Support.thetaSystem n) (res (Reduction.top n).i ⋙ A) ∧
    SegalSpace.Local (Support.thetaSystem (n+1))
      ((ran (Reduction.top n).i).obj (res (Reduction.top n).i ⋙ A)) ∧
    SegalSpace.Local (Support.thetaSystem (n+1))
      ((ran (Reduction.top n).i).obj (simplicial N.const)) := by
  obtain ⟨X,rfl⟩ := ranges A
  have w : SegalFibrant (Support.thetaSystem (n+1)) X := (SegalSpace.local_iff _ _).mp k
  exact ⟨(SegalSpace.local_iff _ _).mpr (Theta.Positive.Outer.UnitPaths.Globe.segal w),
    local_iso (comparison (thetaBasis n) X)
      ((SegalSpace.local_iff _ _).mpr ((thetaBasis n).right_segal w)),segal_extension s⟩

end
end WeakUnits.Geometry.Sites.Skeleton
