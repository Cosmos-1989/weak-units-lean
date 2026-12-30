module
public import WeakUnits.StrictGeneratorMaps
public import WeakUnits.StrictActiveSquares

@[expose] public section

/-! # Unique lifting of actual strict decompositions in free three-computads -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
open Rewriting.FreeTower
noncomputable section
variable {P Q R : Internal.Computad} {F : Three.Hom P.T Q.T}
theorem Preserves.on_shapes (h : Preserves P Q F) :
    NerveStep.Pulls ((description 3).tests.map F) :=
  (NerveStep.Pulls.iff_up (f := (description 3).tests.map F)).mp h.ambient

/-- Lifting for actual strict functors between the shapes of
the three-dimensional nerve, including refinements. -/
theorem Preserves.decompositions (h : Preserves P Q F) :
    (description 3).LiftsDecompositions F :=
  ((description 3).lifts_iff F).mpr h.on_shapes

theorem lift_unique
    (a : ∀ i, ∃ j, (cells 3 1).map F (P.named₁ i) = Q.named₁ j)
    (b : ∀ i, ∃ j, (cells 3 2).map F (P.named₂ i) = Q.named₂ j)
    (c : ∀ i, ∃ j, (cells 3 3).map F (P.named₃ i) = Q.named₃ j)
    {x : (theta 3).Obj} (r : P.Arrow)
    (u : Three.Hom ((description 3).shape x) Q.T)
    (e : Three.mul ((description 3).principal x) u = Three.mul r F) :
    ∃ v : Three.Hom ((description 3).shape x) P.T,
      (Three.mul ((description 3).principal x) v = r ∧ Three.mul v F = u) ∧
      ∀ w : Three.Hom ((description 3).shape x) P.T,
        Three.mul ((description 3).principal x) w = r → Three.mul w F = u → w = v :=
  (description 3).principal_lift
    ((preserves_iff (P := P) (Q := Q) (F := F)).mpr ⟨a,b,c⟩).decompositions r u e

end
end WeakUnits.StrictTower.Globes.Internal.Computad
