module
public import Geometry.UniversalSkeletonPoint

@[expose] public section

/-! # A top-globe test for all homotopy fibres of the restriction unit in every shape -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

open HomotopicalAlgebra SSet.modelCategoryQuillen
namespace AtShape
variable {A : Full (theta (n+1))} (z : (theta (n+1)).Obj)

abbrev base (A : Full (theta (n+1))) := res (Reduction.top n).i ⋙ A
abbrev comparisonAt (A : Full (theta (n+1))) :=
  (unit (Reduction.top n).i A).app (op z)

abbrev stratum (A : Full (theta (n+1))) (v : (space z (base A)) _⦋0⦌) :=
  Vertex.fibre (comparisonAt z A) v

theorem all_zero (k : SegalSpace.Local (Support.thetaSystem (n+1)) A)
    (t : Sites.Truncated A) (v : (space z (base A)) _⦋0⦌) :
    Small.ZeroType (stratum z A v : SSet) := by
  obtain ⟨a,w,_⟩ := unique z (base A) v
  have h := ((fixed_boundary a (lowerCategory z) k).truncated t).zero (op z)
  rw [← w]
  exact Vertex.after_base_change ((labelling a).at_shape (op z)) (discrete z) (universal z) h

structure ZeroFibres (A : Full (theta (n+1))) : Prop where
  source : SSet.KanComplex (A.obj (op z))
  target : SSet.KanComplex (space z (base A))
  map : Fibration (comparisonAt z A)
  fibres : ∀ v, Small.ZeroType (stratum z A v : SSet)

theorem criterion (k : SegalSpace.Local (Support.thetaSystem (n+1)) A) :
    Sites.Truncated A ↔ ∀ w : (theta (n+1)).Obj, ZeroFibres w A := by
  constructor
  · intro t w
    exact ⟨Fibrant.values k.1 _,Fibrant.values (ran_segal (cut_segal k)).1 _,unit_kan (thetaBasis n) _ k.1 _,
      all_zero w k t⟩
  exact fun h => (GlobeBoundary.detection A).mpr (h (Theta.Collapse.topGlobe (n+1)).obj).fibres

theorem free_test (k : SegalSpace.Local (Support.thetaSystem (n+1)) A) :
    freeTest A ↔ ∀ w : (theta (n+1)).Obj, ZeroFibres w A :=
  test_iff.symm.trans (criterion k)

end AtShape

end
end WeakUnits.Geometry.Sites.Skeleton
