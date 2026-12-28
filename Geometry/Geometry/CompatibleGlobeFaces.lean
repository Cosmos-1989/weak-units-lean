module
public import Geometry.ParallelFacePushout
public import Geometry.HomotopyPushouts

@[expose] public section

/-! # The compatible boundary square consists of Kan complexes and fibrations -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

namespace GlobeBoundary
open Theta.UniversalPair Theta.Collapse
open HomotopicalAlgebra SSet.modelCategoryQuillen
variable {B : Full (theta n)} {A : Full (theta (n+1))}

theorem border_mono (n : ℕ) : CategoryTheory.Mono (border n) :=
  (mono_iff _).mpr (fun _ _ _ _ h => Subtype.ext h)

theorem restriction_fibration (k : Fibrant B) : Fibration (restriction B) :=
  (fibration_iff _).mpr (SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
    (SSet.modelCategoryQuillen.J.rlp_of_isIso (Cylinders.eval (topGlobe n).obj B).inv)
    ((fibration_iff _).mp (pre_fibration (border_mono n) k)))

theorem fibrant (k : Fibrant B) :
    Sites.FibrantSquare (project B false) (project B true) (restriction B) (restriction B) :=
  ⟨compatible B,Fibrant.values (ran_fibrant _ k) _,k.values _,k.values _,k.mapping _,
    restriction_fibration k,(fibration_iff _).mpr (MorphismProperty.of_isPullback (compatible B)
      ((fibration_iff _).mp (restriction_fibration k)))⟩

abbrev lower (A : Full (theta (n+1))) := res (Reduction.top n).i ⋙ A
abbrev compare (A : Full (theta (n+1))) :=
  (unit (Reduction.top n).i A).app (Prescribed.globe n)

theorem compare_project (A : Full (theta (n+1))) (e : Bool) :
    compare A ≫ project (lower A) e = A.map (opHom ((topRim n).face e)) := by
  let i := (Reduction.top n).i
  have h : (res i).whiskerLeft (unit i A) ≫ counit i (res i ⋙ A) = 𝟙 (res i ⋙ A) :=
    Functor.ranCounit_app_whiskerLeft_ranAdjunction_unit_app _ _
  let f := opHom ((topRim n).face e)
  have t := (unit i A).naturality f
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun v => v ≫ _) t.symm).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (fun g => A.map f ≫ g) (NatTrans.congr_app h (op (topGlobe n).obj))).trans
    (Category.comp_id _)

end GlobeBoundary

end
end WeakUnits.Geometry.Sites.Skeleton
