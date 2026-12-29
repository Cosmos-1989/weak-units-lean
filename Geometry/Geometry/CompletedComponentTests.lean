module
public import Geometry.AlgebraObjectComponents
public import WeakUnits.TwoObjectMappingTest

@[expose] public section

/-! # Two tests on mathlib connected components of completed mapping spaces -/
namespace WeakUnits.Geometry.KanQuillen.Sections
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
open Theta.Positive.Rect.Algebra.DwyerKan
open Theta.Positive.Rect.Algebra.DwyerKan.Derived
variable {n : ℕ} {U V : Theta.Pre (product (n+1))}

theorem commute_components {A B : Pasting.Simp} (f : Pasting.Map A B) (z : A.components) :
    Small.components (diagram B) (f.components z) =
      SSet.mapπ₀ (arrow f) (Small.components (diagram A) z) :=
  Quotient.inductionOn z fun _ => rfl

theorem surj_components {A B : Pasting.Simp} (f : Pasting.Map A B) :
    Function.Surjective f.components ↔ Function.Surjective (SSet.mapπ₀ (arrow f)) := by
  let a : A.components ≃ _ := Small.components (diagram A)
  let b : B.components ≃ _ := Small.components (diagram B)
  constructor
  · intro h y
    obtain ⟨v,rfl⟩ := b.surjective y
    obtain ⟨u,rfl⟩ := h v
    exact ⟨a u,(commute_components f u).symm⟩
  intro h v
  obtain ⟨x,e⟩ := h (b v)
  obtain ⟨u,rfl⟩ := a.surjective x
  exact ⟨u,b.injective ((commute_components f u).trans e)⟩

theorem inj_components {A B : Pasting.Simp} (f : Pasting.Map A B) :
    Function.Injective f.components ↔ Function.Injective (SSet.mapπ₀ (arrow f)) := by
  let a : A.components ≃ _ := Small.components (diagram A)
  let b : B.components ≃ _ := Small.components (diagram B)
  constructor
  · intro h x y e
    obtain ⟨u,rfl⟩ := a.surjective x
    obtain ⟨v,rfl⟩ := a.surjective y
    exact congrArg a (h (b.injective ((commute_components f u).trans
      (e.trans (commute_components f v).symm))))
  intro h u v e
  exact a.injective (h ((commute_components f u).symm.trans
    ((congrArg b e).trans (commute_components f v))))

theorem precomposition (d : Input U) (e : Input V) (f : Theta.Transform U V) :
    Test e f ↔ Function.Surjective (SSet.mapπ₀ (arrow (pre f U))) ∧
      Function.Injective (SSet.mapπ₀ (arrow (pre f V))) :=
  (pre_test d e f).trans (and_congr (surj_components _) (inj_components _))

theorem postcomposition (d : Input U) (e : Input V) (f : Theta.Transform U V) :
    Test e f ↔ Function.Surjective (SSet.mapπ₀ (arrow (post f V))) ∧
      Function.Injective (SSet.mapπ₀ (arrow (post f U))) :=
  (post_test d e f).trans (and_congr (surj_components _) (inj_components _))

end
end WeakUnits.Geometry.KanQuillen.Sections
