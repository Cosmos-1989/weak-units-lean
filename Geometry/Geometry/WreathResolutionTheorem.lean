module
public import Geometry.WreathProjectionSpaces
public import Geometry.WreathMarkedChoice

@[expose] public section

/-! # The relative section of a prescribed marked realization and its simultaneous comparison -/
namespace WeakUnits.Geometry.Localization.Wreath.Resolution
open CategoryTheory Opposite Categories
open scoped Simplicial WeakUnits.Geometry.Sites
open Ordinary (Relative RelFun Change Zigzag)
open Theta.Direct (spaces backward UniversalRealization)
open Sites (thetaModels intrinsic chooseIntrinsic)
noncomputable section
universe i j
variable {n : ℕ} {I : Relative.{i,j}}
open Ordinary (DiagramInverses)
abbrev realized (R : UniversalRealization) := R.functor.follow (present 4)

theorem compared (R : UniversalRealization) :
    DiagramInverses (realized R) chooseIntrinsic := by
  have h : DiagramInverses (present 4) (extract 4) := by
    unfold DiagramInverses
    rw [(strict_present 4).1,(strict_present 4).2]
    exact ⟨fun _ _ => .refl _,.refl _⟩
  rw [← strict_factorization.2]
  exact R.compared.comp h

theorem lemma_13_1 (R : UniversalRealization) :
    ∃ (H : RelFun (thetaModels 4) (thetaModels 4))
      (p : Change H (chooseIntrinsic.follow (realized R)))
      (q : Change H (.identity (thetaModels 4))), Family p ∧ Family q :=
  (theta_families _ _).mp (.rev (compared R).2)

theorem standard_section :
    ∃ (H : RelFun (thetaModels 4) (thetaModels 4))
      (p : Change H (chooseIntrinsic.follow intrinsic))
      (q : Change H (.identity (thetaModels 4))), Family p ∧ Family q :=
  lemma_13_1 standard

theorem all_realizations (R S : UniversalRealization) :
    ∃ (H : RelFun Cells.Algebraic.source (thetaModels 4))
      (p : Change H (realized R)) (q : Change H (realized S)), Family p ∧ Family q :=
  (theta_families _ _).mp ((R.zigzag.rev.join S.zigzag).post (present 4))

end
end WeakUnits.Geometry.Localization.Wreath.Resolution
