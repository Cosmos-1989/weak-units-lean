module
public import WeakUnits.IntrinsicHistoryOrder

@[expose] public section

/-! # The unique change of names from positions to intrinsic occurrences -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Computad.Occurrences Rewriting.Syntax Words Cutting
open Rewriting.Marked (Graph precedes)
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {l k : Steps3 P.syntax₃}

def name (h : P.Runs₃ a l) : Fin l.length → E (P.top a) :=
  (change_names (P.numbering h) (data (P.top a))).choose

theorem labels_occurrences (h : P.Runs₃ a l) :
    Relabels (P.numbering h) (data (P.top a)) (P.name h) :=
  (change_names _ _).choose_spec

theorem name_unique (h : P.Runs₃ a l) {f : Fin l.length → E (P.top a)}
    (e : ∀ {w m}, Rewriting.Marked.Graph l m w → run (P.top a) (w.map f) m) : f = P.name h :=
  Relabels.unique (D := P.numbering h) (F := data (P.top a)) e (P.labels_occurrences h)

theorem name_bijective (h : P.Runs₃ a l) :
    Function.Injective (P.name h) ∧ Function.Surjective (P.name h) := by
  have r : Relabels (P.numbering h) (data (P.top a)) (P.name h) := P.labels_occurrences h
  obtain ⟨g,_,_,t⟩ := r.inverse
  exact ⟨r.inj,fun i => ⟨g i,t i⟩⟩

theorem name_order (h : P.Runs₃ a l) (i j : Fin l.length) :
    R (P.top a) (P.name h i) (P.name h j) ↔ precedes l i j :=
  (Relabels.frame (P.labels_occurrences h)).order i j

theorem name_graph (h : P.Runs₃ a l) (w : List (Fin l.length)) (m : Steps3 P.syntax₃) :
    Rewriting.Marked.Graph l m w ↔ run (P.top a) (w.map (P.name h)) m := by
  have r : Relabels (P.numbering h) (data (P.top a)) (P.name h) := P.labels_occurrences h
  refine ⟨fun t => r t,fun t => ?_⟩
  obtain ⟨g,e,v,_⟩ := r.inverse
  have k := e t
  rw [List.map_map,show g ∘ P.name h = id from funext v,List.map_id] at k
  exact k

end
end WeakUnits.StrictTower.Globes.Internal.Computad
