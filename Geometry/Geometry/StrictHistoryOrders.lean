module
public import Geometry.OccurrenceExchange
public import Geometry.OccurrenceRefinement
public import WeakUnits.StrictCellHistories

@[expose] public section

/-! # Monotone numberings and histories of internal two- and three-cells -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)

abbrev Boxes (b : (Globes.cells 3 2).obj P.H) :=
  Events (planeBook P.syntax₂) (P.planar b).principal.val

abbrev Extensions₂ (b : (Globes.cells 3 2).obj P.H) :=
  Extension (planeBook P.syntax₂) (P.planar b).principal.val

def planar_histories (b : (Globes.cells 3 2).obj P.H) :
    Extensions₂ P b ≃ {l // P.Runs₂ b l} :=
  (Occurrence.planar (P.planar b).principal).trans
    (Equiv.subtypeEquivRight (fun l => (P.runs_plane b l).symm))

abbrev Occ := Events (spaceBook P.syntax₃) (P.top a).val
abbrev Extensions := Extension (spaceBook P.syntax₃) (P.top a).val

def histories : Extensions P a ≃ {l // P.Runs₃ a l} :=
  (Occurrence.based (P.top a)).trans
    (Equiv.subtypeEquivRight (fun l => (P.runs_volume a l).symm))

theorem idle : IsEmpty (Occ P a) ↔ Globes.Internal.Old 3 P.k a :=
  ⟨fun h => (P.idle a).mpr fun i => h.false ⟨i⟩,
    fun h => ⟨fun i => (P.idle a).mp h i.name⟩⟩

theorem exchange {p q : List (E (P.top a))} {i j : Occ P a} {t : Extensions P a}
    (e : word t.val = p ++ i.name :: j.name :: q) :
    (∃! s : Extensions P a, Adjacent Rewriting.Swap (p.length + 1)
      (histories P a t).val (histories P a s).val) ↔ ¬ i ≤ j ∧ ¬ j ≤ i :=
  Occurrence.exchange e

def decomposition (h : ¬ Globes.Internal.Old 3 P.k a) :
    FactorsOf (P.top a) ≃o ChainsAt (P.top a) :=
  Occurrence.decomposition ((P.volume_positive a).mp h)

theorem single (f : FactorsOf (P.top a)) :
    f.terms = [P.top a] ↔ (Occurrence.chainOf f).flag.val = [] :=
  Occurrence.singleton_iff f

end
end WeakUnits.Geometry.Subdivision.StrictHistories
