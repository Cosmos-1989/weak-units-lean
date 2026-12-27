module
public import WeakUnits.FoldTop

@[expose] public section

/-! # Slotwise composition is independent of the free presentation -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Interval.Stack Strict3 Cube CutMaps Cutting Join
open Join.Nerves (comparison induced typeOf)
open Pasting (HEquiv KanTest)
open Pasting.Fillers (Acyclic)

def folded₂ {x : X.Arrow₂} (p : Fibre X.nerve₂ x) : Fibre X.nerve₂ x :=
  (X.projection₂ x).lift.app ((X.projection₂ x).project.app p)

def interpret₂ {x : X.Arrow₂} (p : Fibre X.nerve₂ x) : PlanarFibre (X.read₂ x) :=
  Fibre.image X.present₂.iso rfl p

theorem fold_read₂ {x : X.Arrow₂} (p : Fibre X.nerve₂ x) :
    X.interpret₂ (X.folded₂ p) = Computad.PlanarFibre.foldTop (X.interpret₂ p) :=
  (Fibre.exchange X.present₂.iso (r := x) rfl).right _

theorem slotwise₂ {x : X.Arrow₂} (p q : Fibre X.nerve₂ x) :
    (planeAssembly (X.read₂ x).principal.val).Collapsed
      (Computad.PlanarFibre.erase (X.interpret₂ p)).columns
      (Computad.PlanarFibre.erase (X.interpret₂ q)).columns ↔ q = X.folded₂ p := by
  rw [Computad.PlanarFibre.folded,← X.fold_read₂ p]
  exact ⟨fun e => (Fibre.exchange X.present₂.iso (r := x) rfl).inj e,
    congrArg (X.interpret₂ (x := x))⟩

def folded₃ {x : X.Arrow₃} (p : Fibre X.nerve₃ x) : Fibre X.nerve₃ x :=
  (X.projection₃ x).lift.app ((X.projection₃ x).project.app p)

def interpret₃ {x : X.Arrow₃} (p : Fibre X.nerve₃ x) : SpatialFibre (X.read₃ x) :=
  Fibre.image X.present₃.iso rfl p

theorem fold_read₃ {x : X.Arrow₃} (p : Fibre X.nerve₃ x) :
    X.interpret₃ (X.folded₃ p) = Computad.SpatialFibre.foldTop (X.interpret₃ p) :=
  (Fibre.exchange X.present₃.iso (r := x) rfl).right _

theorem slotwise₃ {x : X.Arrow₃} (p q : Fibre X.nerve₃ x) :
    (spaceAssembly (X.read₃ x).principal.val).Collapsed
      (Computad.SpatialFibre.erase (X.interpret₃ p)).columns
      (Computad.SpatialFibre.erase (X.interpret₃ q)).columns ↔ q = X.folded₃ p := by
  rw [Computad.SpatialFibre.folded,← X.fold_read₃ p]
  exact ⟨fun e => (Fibre.exchange X.present₃.iso (r := x) rfl).inj e,
    congrArg (X.interpret₃ (x := x))⟩

end FreeTower

end
end WeakUnits.Rewriting
