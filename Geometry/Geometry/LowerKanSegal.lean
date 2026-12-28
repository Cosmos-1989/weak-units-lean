module
public import Geometry.StrictSkeletonFormula
public import Geometry.SegalPresheaves
public import WeakUnits.FreeRestrictedCore

@[expose] public section

/-! # Restriction of the generating Segal maps and arbitrary Segal right extensions -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

open Theta.Strings.Representable (lower_fibration)

abbrev lowerCore (z : (theta (n+1)).Obj) :=
  (res (Reduction.top n).i).whiskerLeft (SegalSpace.core (Support.thetaSystem (n+1)) z)

theorem lower_core_trivial (z : (theta (n+1)).Obj) {B : Full (theta n)}
    (k : SegalSpace.Local (Support.thetaSystem n) B) :
    Small.Trivial (pre (lowerCore z) B) :=
  (Small.trivial_iff _).mpr
    ((Theta.Positive.Entire.Core.restrict_iff _).mpr (lower_fibration z ((SegalSpace.local_iff _ _).mp k)))

theorem lower_core (z : (theta (n+1)).Obj) :
    SegalSpace.equivalences (Support.thetaSystem n) (lowerCore z) :=
  (SegalSpace.read_test _).mpr (fun _ k =>
    Pasting.HEquiv.of_trivial ((Theta.Positive.Entire.Core.restrict_iff _).mpr (lower_fibration z k)))

theorem pre_ran (f : F ⟶ G) (i : Theta.Fun D C) (T : Full D) :
    pre f ((ran i).obj T) = (enriched G (counit i T)).hom ≫
      pre ((res i).whiskerLeft f) T ≫ (enriched F (counit i T)).inv := by
  apply (cancel_mono (enriched F (counit i T)).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact restrict_pre _ _

theorem ran_segal {B : Full (theta n)} (k : SegalSpace.Local (Support.thetaSystem n) B) :
    SegalSpace.Local (Support.thetaSystem (n+1)) ((ran (Reduction.top n).i).obj B) := by
  refine ⟨ran_fibrant _ k.1,fun z => ?_⟩
  rw [pre_ran]
  exact trivial_comp (Small.trivial_iso _) (trivial_comp (lower_core_trivial z k)
    (Small.trivial_iso (enriched _ _).symm))

end
end WeakUnits.Geometry.Sites.Skeleton
