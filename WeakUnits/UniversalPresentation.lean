module
public import WeakUnits.UniversalLabels
public import WeakUnits.GlobeAction
public import WeakUnits.UniversalRealizationDiagram

@[expose] public section

/-! # The same inverse, labels and localization for any universal realization -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Outer (CompleteSegal)
open Realization (Pointwise Presents insert)
open Realization.Lambda (link)
namespace UniversalRealization
variable (R : UniversalRealization)

theorem labelled_at {X Y : source.Obj} (f : source.Hom X Y) :
    ThetaAction (R.labels X) (R.labels Y) f.val (R.map f) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := R.induced X
  obtain ⟨b₀,b₁,b₂,b₃,b₄⟩ := R.induced Y
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    exact (congrArg ((R.map f).val (theta 4).pt).app (a₀ x)).trans
      ((R.on_name f _ _ (String.point_map (FourNerve.onFirst f.val) (a := PUnit.unit) x)).trans
        (b₀ _).symm)
  · intro u x
    exact (congrArg ((R.map f).val ((Disks.globes 4).upper (0 : Fin 4))).app (a₁ u x)).trans
      ((R.on_name f _ _ (FourNerve.disk₁ f.val x)).trans (b₁ _ _).symm)
  · intro u x
    exact (congrArg ((R.map f).val ((Disks.globes 4).upper (1 : Fin 4))).app (a₂ u x)).trans
      ((R.on_name f _ _ (FourNerve.disk₂ f.val x)).trans (b₂ _ _).symm)
  · intro u x
    exact (congrArg ((R.map f).val ((Disks.globes 4).upper (2 : Fin 4))).app (a₃ u x)).trans
      ((R.on_name f _ _ (FourNerve.disk₃ f.val x)).trans (b₃ _ _).symm)
  · intro u x
    exact (congrArg ((R.map f).val ((Disks.globes 4).upper (3 : Fin 4))).app (a₄ u x)).trans
      ((R.on_name f _ _ (FourNerve.disk₄ f.val x)).trans (b₄ _ _).symm)

theorem labelled : Labelled R.functor :=
  ⟨R.labels,fun f => R.labelled_at f⟩

theorem presentation : Presentation R.functor backward :=
  presentation_of R.labelled (fun f => R.detects_map f) detects.2 R.compared

theorem localization : Ordinary.LocalizedInverses R.functor backward :=
  R.compared.localize_both laws (space_laws 4) ids (space_ids 4)

/-- Realizations satisfying the same universal property are related
by strict natural zigzags over the full source category. -/
theorem independent (T : UniversalRealization) : Zigzag R.functor T.functor :=
  R.zigzag.rev.join T.zigzag

end UniversalRealization
end
end WeakUnits.Theta.Direct
