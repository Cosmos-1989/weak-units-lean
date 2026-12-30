module
public import Geometry.EnrichedBoundaryTheorem
public import Geometry.CartesianTower

@[expose] public section

/-! # The category of labelled strict three-categories over varying spaces -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
/-- The discrete nerve, retaining all strict functors. -/
def nerve (n : ℕ) : StrictCat n ⥤ Full (theta n) where
  obj B := simplicial (N (n := n) B.val).const
  map g := transform ((StrictTower.shapes n).map g).const
  map_id B := by
    have e : (StrictTower.shapes n).map ((strict n).one B.val) =
        (SetIso.refl (N (n := n) B.val)).to := NatMap.ext fun _ => (strict n).right _
    exact congrArg (fun z => transform z.const) e
  map_comp f g := congrArg (fun z => transform z.const)
    ((StrictTower.shapes n).map_mul f g).symm

abbrev Raw := Comma (nerve 3) (restrictAlong (Reduction.top 3).i)

def eligible : ObjectProperty Raw := fun P =>
  SegalSpace.Local (Support.thetaSystem 4) P.right ∧ Sites.Truncated P.right

abbrev Input := eligible.FullSubcategory

def forget : Input ⥤ Label (Reduction.top 3).i where
  obj P := ⟨(nerve 3).obj P.obj.left,P.obj.right,P.obj.hom⟩
  map f := ⟨(nerve 3).map f.hom.left,f.hom.right,f.hom.w⟩
  map_id P := by
    apply Comma.hom_ext
    · exact (nerve 3).map_id _
    · rfl
  map_comp f g := by
    apply Comma.hom_ext
    · exact (nerve 3).map_comp _ _
    · rfl

def spaces : Input ⥤ Full (theta 4) := forget ⋙ Label.bundle _

def targets : Input ⥤ Full (theta 4) := forget ⋙ Comma.snd _ _

def right : spaces ⟶ targets where
  app P := (forget.obj P).ambient
  naturality _ _ f := Label.change_ambient (forget.map f)

abbrev label (P : Input) : simplicial (N (n := 3) P.obj.left.val).const ⟶
    res (Reduction.top 3).i ⋙ P.obj.right := P.obj.hom

theorem strict_classes {B : (strict 3).Obj} {X : Full (theta 4)}
    (u : simplicial (N (n := 3) B).const ⟶ res (Reduction.top 3).i ⋙ X)
    (f : SegalSpace.Local (Support.thetaSystem 4) X) (k : Sites.Truncated X) :
    StrictSegal (Support.thetaSystem 4) (classes (fixedBoundary u)) := by
  obtain ⟨Y,rfl⟩ := ranges X
  obtain ⟨v,rfl⟩ := (transformations (N (n := 3) B).const (Y.pull (Reduction.top 3).i)).surjective u
  exact Prescribed.strict v ((density 3).strict B) ((SegalSpace.local_iff _ _).mp f)
    ((zero_fixed (topRim 3) (simplicial Y)).mp k)

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
