module
public import Geometry.HistoryFactorCoordinates

@[expose] public section

/-! # Numbered occurrences in the strict order isomorphism -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook Steps3)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)
variable {l k : Steps3 P.syntax₃}

def position (h : P.Runs₃ a l) : Fin l.length ≃ Occ P a :=
  (Equiv.ofBijective _ (P.name_bijective h)).trans (names _ _).symm

theorem position_name (h : P.Runs₃ a l) (i : Fin l.length) :
    (position P a h i).name = P.name h i := rfl

theorem position_lt (h : P.Runs₃ a l) (i j : Fin l.length) :
    position P a h i < position P a h j ↔ Rewriting.Marked.precedes l i j :=
  P.name_order h i j

theorem position_rename (h : P.Runs₃ a l) (g : P.Runs₃ a k) (i : Fin l.length) :
    position P a g (P.rename h g i) = position P a h i :=
  (names _ _).injective (congrFun (P.rename_name h g) i)

theorem rename_eq (h : P.Runs₃ a l) (g : P.Runs₃ a k) :
    P.rename h g = (position P a h).trans (position P a g).symm := by
  funext i
  apply (position P a g).injective
  exact (position_rename P a h g i).trans ((position P a g).apply_symm_apply _).symm

theorem change_coordinates (e : ¬ Globes.Internal.Old 3 P.k a) (h : P.Runs₃ a l)
    (g : P.Runs₃ a k) (u : Factors P a) :
    (coordinateList P a e g u).map (fun v => v ∘ P.rename h g) = coordinateList P a e h u :=
  P.rename_cuts h g (P.strict_strings.mpr u.valid) ((coordinates P a e g u _).mpr rfl)
    ((coordinates P a e h u _).mpr rfl)

end
end WeakUnits.Geometry.Subdivision.StrictHistories
