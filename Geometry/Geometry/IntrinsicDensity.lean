module
public import Geometry.DerivedDensityTest

@[expose] public section

/-! # Rectangular density on both sites from the derived restriction to globes -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive Sites
open Pasting (KanObject HEquiv)

namespace Sites.Right
variable {d : ℕ}

/-- Restrict to the inert maps, then test the canonical derived unit
for inclusion of the globes. The comma objects at a shape are the
individual generating globes, including all their boundary faces. -/
def segal (F : PositiveDiagram (site d)) : Prop :=
  let R := Globes.levels d
  satisfies R.disks.root ((index R.forget).op ⋙ F)

/-- The intrinsic version keeps only pure shapes and all the globes. -/
def pureSegal (F : PositiveDiagram (PureSite.arrows d)) : Prop :=
  let R := Globes.levels d
  let U := PureSite.region d
  satisfies (R.incidenceOn U (Rect.pure_globe d)) ((index (R.includeInert U)).op ⋙ F)

theorem segal_iff (F : PositiveDiagram (site d)) :
    segal F ↔ Globes.Segal (readPositive ((models (site d)).obj F)) :=
  satisfies_iff (Globes.levels d).disks.root ((index (Globes.levels d).forget).op ⋙ F)

theorem pureSegal_iff (F : PositiveDiagram (PureSite.arrows d)) :
    pureSegal F ↔ Globes.PureSegal (readPositive ((models (PureSite.arrows d)).obj F)) :=
  let R := Globes.levels d
  let U := PureSite.region d
  satisfies_iff (R.incidenceOn U (Rect.pure_globe d))
    ((index (R.includeInert U)).op ⋙ F)

end Sites.Right

open Sites.Right

/-- The unit is the actual map to the pointwise right Kan extension
of a functorial fibrant replacement of the rectangular restriction. -/
theorem lemma_7_2_intrinsic (d : ℕ) :
    (∀ F : PositiveDiagram (site d), segal F → Computation (Rect.rho d) F) ∧
    (∀ F : PositiveDiagram (PureSite.arrows d), pureSegal F →
      Computation (PureSite.rectangles d) F) :=
  ⟨fun F h => compute _ _ (Globes.density (fibrantValues F) ((segal_iff F).mp h)),
    fun F h => compute _ _ (Globes.pure_density (fibrantValues F) ((pureSegal_iff F).mp h))⟩

end
end WeakUnits.Geometry
