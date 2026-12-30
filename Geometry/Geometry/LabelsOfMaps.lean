module
public import Geometry.CylinderRelative

@[expose] public section

/-! # Testing natural maps and arbitrary component representatives by completed labels -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
universe u v
variable {n : ℕ} {J : Type u} [Category.{v} J]
    {A : J ⥤ PositiveDiagram n} {X : J ⥤ Full (theta n)}

namespace Labels

variable (k : ∀ j, Complete (X.obj j)) (f : A ⋙ realization n ⟶ X)

def ofMap : Labels A X where
  fibrant := k
  val j := (label (A.obj j).marking).seq (Positive.arrow (site n) (readMap (f.app j)))
  valid j := (((A.obj j).marking.post (readMap (f.app j))).app
    ⟨_,labelled (A.obj j).marking⟩).property
  commute := by
    intro i j a
    have u := congrArg (fun r : completed (A.obj i).marking ⟶ X.obj j =>
      (label (A.obj i).marking).seq (Positive.arrow (site n) (readMap r))) (f.naturality a)
    exact u.symm.trans (congrArg (fun r => r.seq (Positive.arrow _ (readMap (f.app j))))
      (natural_label (show Marking.Hom (A.obj i).marking (A.obj j).marking from A.map a)))

theorem ofMap_test : (ofMap k f).Universal ↔ ∀ j, pointwise _ (f.app j) :=
  forall_congr' fun j => (extension_test _ (k j) ((ofMap k f).val j)
    ((ofMap k f).valid j) (f := f.app j) rfl).symm

theorem ofMap_relative (j : J) :
    Relative (A.obj j).marking (f.app j ≫ (right X).app j) ((ofMap k f).induced.app j) :=
  relative_link _ (k j) ((ofMap k f).val j) ((ofMap k f).valid j) rfl

variable (p : Labels A X)

theorem representatives : p.Universal ↔ ∀ j, ∃ g,
    Extends (A.obj j).marking (p.val j) g ∧ pointwise _ g :=
  p.test.trans (forall_congr' fun j =>
    (represents_iff _ (p.fibrant j) _ (p.valid j)).symm)

theorem top (w : p.Universal) (j : J) :
    Truncated (completed (A.obj j).marking) ↔ Truncated (X.obj j) := by
  have t := (Presented.topTheta n).invariant (p.induced.app j)
    (fixed _) (full (allMarks (X.obj j))).1 (p.test.mp w j)
  refine Iff.trans ?_ (preserves_top (p.fibrant j))
  exact ⟨fun h => (t.mp ⟨complete _,h⟩).2,fun h => (t.mpr ⟨full _,h⟩).2⟩

end Labels
end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
