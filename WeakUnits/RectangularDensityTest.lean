module
public import WeakUnits.RectangularLimit

@[expose] public section

/-! # Rectangular density on both tree sites, with explicit slice maps -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject)
noncomputable section
variable {n : Nat}
namespace Grid

theorem positive_density (n : Nat) : ∀ A : (standard n).Faces,
    PositiveDensity (standard n) A := by
  rw [standard_eq]
  intro A
  rw [A.unique (canonical n)]
  exact fun _ k s => Globes.density k s

theorem pure_density (n : Nat) : ∀ A : (standard n).Faces,
    PureDensity (standard n) A := by
  rw [standard_eq]
  intro A
  rw [A.unique (canonical n)]
  exact fun _ k s => Globes.pure_density k s

/-- Choose the incidence data before passing to a presheaf. Only the
objectwise Kan hypothesis and the Segal maps on inert globes are used. -/
theorem lemma_7_2 (n : Nat) :
    Nonempty (standard n).Faces ∧
    ∀ A : (standard n).Faces, PositiveDensity (standard n) A ∧ PureDensity (standard n) A :=
  ⟨includes n,fun A => ⟨positive_density n A,pure_density n A⟩⟩
end Grid

end
end WeakUnits.Theta.Positive.PureSite.Direct
