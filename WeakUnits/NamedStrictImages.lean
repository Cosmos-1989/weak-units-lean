module
public import WeakUnits.FreeTowerActiveLifting
public import WeakUnits.InternalPrincipalArrows

@[expose] public section

/-! # Generators inside the final strict three-category -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
open Rewriting.FreeTower
noncomputable section
variable {P Q R : Internal.Computad} {F : Three.Hom P.T Q.T}
/-- The four named families, included into the *final* strict
three-category by the structure maps of the skeleton. -/
def named₀ (P : Internal.Computad) (i : P.O) :=
  (cells 3 0).map P.k ((cells 3 0).map P.m ((cells 3 0).map P.l (P.v i)))
def named₁ (P : Internal.Computad) (i : P.E) :=
  (cells 3 1).map P.k ((cells 3 1).map P.m (P.t i))
def named₂ (P : Internal.Computad) (i : P.I) :=
  (cells 3 2).map P.k (P.s i)
def named₃ (P : Internal.Computad) (i : P.J) := P.u i

structure Preserves (P Q : Internal.Computad) (F : Three.Hom P.T Q.T) : Prop where
  point : ∀ i, ∃ j, (cells 3 0).map F (P.named₀ i) = Q.named₀ j
  edge : ∀ i, ∃ j, (cells 3 1).map F (P.named₁ i) = Q.named₁ j
  face : ∀ i, ∃ j, (cells 3 2).map F (P.named₂ i) = Q.named₂ j
  block : ∀ i, ∃ j, (cells 3 3).map F (P.named₃ i) = Q.named₃ j

theorem at_point (P : Internal.Computad) (i : P.O) :
    (globular 3 0).name (P.named₀ i) =
      (P.partitions.l.seq (P.partitions.m.seq P.partitions.k)).app (x := disk₀) i := by
  unfold named₀
  rw [Reading.natural_name,Reading.natural_name,Reading.natural_name,
    ← Discrete.vertex P.points]
  rfl

theorem at_edge (P : Internal.Computad) (i : P.E) :
    (globular 3 1).name (P.named₁ i) =
      P.partitions.k.app (P.partitions.m.app (P.partitions.t i)) := by
  unfold named₁
  rw [Reading.natural_name,Reading.natural_name]
  rfl

theorem at_face (P : Internal.Computad) (i : P.I) :
    (globular 3 2).name (P.named₂ i) =
      P.partitions.k.app (P.partitions.s i) := by
  unfold named₂
  rw [Reading.natural_name]
  rfl

end
end WeakUnits.StrictTower.Globes.Internal.Computad
