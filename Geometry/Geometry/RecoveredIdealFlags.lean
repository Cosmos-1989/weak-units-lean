module
public import Geometry.HistoryPositions

@[expose] public section

/-! # Decoding the cuts of any history gives the same ordered list of lower sets -/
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

def recover (h : P.Runs₃ a l) (v : Fin l.length → Bool) : Set (Occ P a) :=
  {x | v ((position P a h).symm x) = true}

theorem recover_ideal (h : P.Runs₃ a l) (V : LowerSet (Occ P a)) :
    recover P a h (select V ∘ P.name h) = (V : Set (Occ P a)) := by
  ext x
  change select V (P.name h ((position P a h).symm x)) = true ↔ x ∈ V
  rw [select_iff]
  change position P a h ((position P a h).symm x) ∈ V ↔ x ∈ V
  rw [Equiv.apply_symm_apply]

theorem recover_change (h : P.Runs₃ a l) (g : P.Runs₃ a k) (v : Fin k.length → Bool) :
    recover P a h (v ∘ P.rename h g) = recover P a g v := by
  rw [rename_eq]
  ext x
  simp [recover]

theorem recover_flag (e : ¬ Globes.Internal.Old 3 P.k a) (h : P.Runs₃ a l)
    (u : Factors P a) :
    (coordinateList P a e h u).map (recover P a h) =
      (theorem_3_2 P a e u).flag.val.map (fun V : LowerSet (Occ P a) => (V : Set (Occ P a))) := by
  unfold coordinateList Globes.Internal.Computad.inHistory Occurrence.encode
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun V _ => recover_ideal P a h V)

theorem history_independent (h : P.Runs₃ a l) (g : P.Runs₃ a k) {u : Factors P a}
    {D : List (Fin l.length → Bool)} {F : List (Fin k.length → Bool)}
    (d : P.readsCuts l u.terms D) (f : P.readsCuts k u.terms F) :
    D.map (recover P a h) = F.map (recover P a g) := by
  rw [← P.rename_cuts h g (P.strict_strings.mpr u.valid) f d,List.map_map]
  exact List.map_congr_left fun v _ => recover_change P a h g v

end
end WeakUnits.Geometry.Subdivision.StrictHistories
