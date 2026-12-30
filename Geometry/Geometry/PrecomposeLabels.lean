module
public import Geometry.RowsAsLabels

@[expose] public section

/-! # Change of marked source in a natural labelling -/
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
variable {B : J ⥤ PositiveDiagram n} (p : Labels A X)

abbrev entry (a : B ⟶ A) (i : J) :
    Marking.Hom (B.obj i).marking (A.obj i).marking := a.app i

def pull (a : B ⟶ A) : Labels B X where
  fibrant := p.fibrant
  val i := (entry a i).map.seq (p.val i)
  valid i := (((entry a i).pre _).app ⟨_,p.valid i⟩).property
  commute := by
    intro i j u
    have e := congrArg (fun f : Marking.Hom (B.obj i).marking (A.obj j).marking =>
      f.map.seq (p.val j)) (a.naturality u)
    exact (congrArg (fun r => (entry a i).map.seq r) (p.commute u)).trans e.symm

theorem pull_map (a : B ⟶ A) (i : J) :
    (p.pull a).induced.app i = send (entry a i) ≫ p.induced.app i := by
  have t := natural_link (p.pull a |>.fibrant i) ((p.pull a).val i) ((p.pull a).valid i)
    (p.fibrant i) (p.val i) (p.valid i) (entry a i) (𝟙 (X.obj i)) rfl
  rw [show onMap (𝟙 (X.obj i)) = 𝟙 _ from (lambda n).map_id _,Category.comp_id] at t
  exact t

theorem pull_universal (w : p.Universal) (a : B ⟶ A)
    (k : ∀ i, pointwise _ (send (entry a i))) : (p.pull a).Universal := by
  apply (p.pull a).test.mpr
  intro i
  rw [pull_map]
  exact Families.pointwise_comp (k i) (p.test.mp w i)

theorem pull_iso (w : p.Universal) (a : B ≅ A) : (p.pull a.hom).Universal :=
  p.pull_universal w _ (fun i => Families.pointwise_iso ((realization n).mapIso (a.app i)))

end Labels
end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
