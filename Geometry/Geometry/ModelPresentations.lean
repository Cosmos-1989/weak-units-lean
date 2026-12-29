module
public import Geometry.PresheafFibrantObjects
public import Geometry.PresheafWeakMaps
public import Geometry.SegalPresheaves

@[expose] public section

/-! # The four model structures used for free attachment, completion and truncation -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}

open WeakUnits.Geometry.Recognition
variable (P : Presented I)
open HomotopicalAlgebra
open Presented
open Theta.Site

/-- The original localization functor realizes the class of weak
equivalences of this model category. -/
theorem presents : letI := model P
    P.realize.IsLocalization (weakEquivalences (Full I)) := by
  let := model P
  exact inferInstanceAs (P.realize.IsLocalization P.tested)

theorem monotone {P Q : Presented I} (h : ∀ T, Q.models T → P.models T) :
    P.tested ≤ Q.tested :=
  fun _ _ _ l T k => l _ (h T k)

theorem injective (I : Theta.Cat) :
    letI := model (fibrantDiagrams I)
    (∀ X : Full I, IsFibrant X ↔ Sites.Fibrant X) ∧
      weakEquivalences (Full I) = pointwise I := by
  refine ⟨fibrant _ ,?_⟩
  ext _ _ f
  exact basic_iff f

theorem segal (S : Support I) :
    letI := model (SegalSpace.presentation S)
    (∀ X : Full I, IsFibrant X ↔ SegalSpace.Local S X) ∧
      weakEquivalences (Full I) = SegalSpace.equivalences S :=
  ⟨fibrant _,rfl⟩

theorem complete (n : ℕ) :
    letI := model (completeTheta n)
    (∀ X : Full (theta n), IsFibrant X ↔ Complete X) ∧
      (∀ X : Full (theta n), IsCofibrant X) ∧
      (completeTheta n).realize.IsLocalization (weakEquivalences (Full (theta n))) :=
  ⟨fibrant _,cofibrant _,presents _⟩

theorem truncated (n : ℕ) :
    letI := model (topTheta n)
    (∀ X : Full (theta n), IsFibrant X ↔ spaces n X) ∧
      (∀ X : Full (theta n), IsCofibrant X) ∧
      (topTheta n).realize.IsLocalization (weakEquivalences (Full (theta n))) :=
  ⟨fibrant _,cofibrant _,presents _⟩

theorem tower (n : ℕ) :
    pointwise (theta n) ≤ (SegalSpace.presentation (Support.thetaSystem n)).tested ∧
    (SegalSpace.presentation (Support.thetaSystem n)).tested ≤ (completeTheta n).tested ∧
    (completeTheta n).tested ≤ (topTheta n).tested :=
  ⟨fun _ _ => inverts_pointwise _,monotone (SegalSpace.complete_segal n),
    monotone (fun _ => top_complete n _)⟩

end
end WeakUnits.Geometry.Sites.Recognition
