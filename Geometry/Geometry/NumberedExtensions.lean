module
public import Geometry.HistoryPositions

@[expose] public section

/-! # The extension returned by a strict history enumerates its intrinsic occurrences -/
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

def linearization (h : P.Runs₃ a l) := (histories P a).symm ⟨l,h⟩

theorem schedule_iff (p : Extensions P a) (h : P.Runs₃ a l) :
    histories P a p = ⟨l,h⟩ ↔ run (P.top a) (word p.val) l := by
  let K := spaceBook P.syntax₃
  let v : Histories (Rewriting.model3 P.syntax₃) (P.top a).val :=
    ⟨l,(reading_iff _ _).mp ((P.runs_volume a l).mp h)⟩
  exact (show histories P a p = ⟨l,h⟩ ↔ Occurrence.histories K (P.top a).val p = v from
    by rw [Subtype.ext_iff,Subtype.ext_iff]; rfl).trans
    (histories_iff _ _)

open Rewriting.Marked (number plain_number labels_number)

theorem numbered_word (h : P.Runs₃ a l) :
    word (linearization P a h).val = (List.finRange l.length).map (P.name h) := by
  apply (data (P.top a)).named
  · exact (schedule_iff P a _ h).mp ((histories P a).apply_symm_apply _)
  exact (P.name_graph h _ _).mp ⟨number l,.refl _,plain_number _,labels_number _⟩

theorem numbered_length (h : P.Runs₃ a l) :
    (spaceBook P.syntax₃).top.count (P.top a).val = l.length := by
  simpa only [word,List.length_ofFn,List.length_map,List.length_finRange] using
    congrArg List.length (numbered_word P a h)

end
end WeakUnits.Geometry.Subdivision.StrictHistories
