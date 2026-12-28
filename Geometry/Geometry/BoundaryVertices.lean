module
public import Geometry.CompatibleGlobeFaces
public import Geometry.FreeBoundaryLabels

@[expose] public section

/-! # Vertices of the right extension are exactly the parallel pairs, compatibly with the projections -/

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
variable (A : Full (theta (n+1)))

def fromLabel : FreeLabel A ≃ (top (lower A)) _⦋0⦌ :=
  (vertices _ _).trans (((labelIso (lower A)).symm.app (op ⦋0⦌)).toEquiv)

def atPair : Sides ((read A).level 0) ≃ (top (lower A)) _⦋0⦌ :=
  (pairs A).symm.trans (fromLabel A)

theorem label_projection (a : FreeLabel A) (e : Bool) :
    (project (lower A) e).app _ (fromLabel A a) = (pairs A a).side e := by
  rw [← side_formula]
  change ((labelIso (lower A)).inv ≫ (labelIso (lower A)).hom ≫
    pre (side n e) (lower A) ≫ (Cylinders.eval _ (lower A)).hom).app _ (vertices _ _ a) = _
  rw [Iso.inv_hom_id_assoc]
  let a₀ : UniversalPair.Label (read A) := (target (skeleton n).const (lower A)).symm a
  refine Eq.trans ?_ (UniversalPair.value_side a₀ e).symm
  exact congrArg ((a₀.val (topGlobe n).obj).app (m := 0))
    ((skeleton n).ident ((UniversalPair.generator n).side e))

theorem projection (p : Sides ((read A).level 0)) (e : Bool) :
    (project (lower A) e).app _ (atPair A p) = p.side e := by
  change (project _ e).app _ (fromLabel A ((pairs A).symm p)) = _
  rw [label_projection,Equiv.apply_symm_apply]

end GlobeBoundary

end
end WeakUnits.Geometry.Sites.Skeleton
