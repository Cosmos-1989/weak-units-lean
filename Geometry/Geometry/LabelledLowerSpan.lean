module
public import Geometry.LabelledStrictRestriction

@[expose] public section

/-! # Both legs of the fixed-boundary construction restrict naturally on the lower site -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
abbrev restrict₃ := restrictAlong (Reduction.top 3).i

def left₃ : spaces ⋙ restrict₃ ⟶ (categories ⋙ nerve 4) ⋙ restrict₃ :=
  Functor.whiskerRight left _

def right₃ : spaces ⋙ restrict₃ ⟶ targets ⋙ restrict₃ :=
  Functor.whiskerRight right _

def inputs : lower ⟶ targets ⋙ restrict₃ where
  app P := label P
  naturality _ _ w := w.hom.w

theorem identifies (P : Input) :
    ∃ i : lower.obj P ≅ (spaces ⋙ restrict₃).obj P,
      i.hom ≫ right₃.app P = inputs.app P ∧
      i.hom ≫ left₃.app P = lowerIso.hom.app P :=
  (formula_for (frames P).choose_spec).lower

instance lower_left (P : Input) : IsIso (left₃.app P) := by
  obtain ⟨i,-,h⟩ := identifies P
  have e : left₃.app P = i.inv ≫ lowerIso.hom.app P := by
    rw [← h,i.inv_hom_id_assoc]
  rw [e]
  infer_instance

instance : IsIso left₃ := (NatTrans.isIso_iff_isIso_app left₃).mpr lower_left

def base : lower ≅ spaces ⋙ restrict₃ := lowerIso ≪≫ (asIso left₃).symm

theorem base_left : base.hom ≫ left₃ = lowerIso.hom := by
  change (lowerIso.hom ≫ inv left₃) ≫ left₃ = _
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem base_right : base.hom ≫ right₃ = inputs := by
  apply NatTrans.ext
  funext P
  obtain ⟨i,e,w⟩ := identifies P
  have t : base.hom.app P = i.hom := by
    apply (cancel_mono (left₃.app P)).mp
    exact (NatTrans.congr_app base_left P).trans w.symm
  rw [NatTrans.comp_app,t,e]

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
