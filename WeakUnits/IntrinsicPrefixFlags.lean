module
public import WeakUnits.HistoryOccurrenceNames
public import WeakUnits.RelabelledCuts

@[expose] public section

/-! # Transporting the cuts of a strict factorization to any history -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Computad.Occurrences Rewriting.Syntax Words Cutting
open Rewriting.Marked (Graph precedes)
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {l k : Steps3 P.syntax₃}
variable {p q : List (TopCells 3 P.T)} {U V : List (E (P.top a) → Bool)}

def intrinsicCuts (a : TopCells 3 P.T) (p : List (TopCells 3 P.T))
    (U : List (E (P.top a) → Bool)) : Prop :=
  (data (P.top a)).Matches (P.underlyingTerms p) U

theorem intrinsic_exists (s : StringOf P.T p a) :
    ∃ U, P.intrinsicCuts a p U ∧ ∀ V, P.intrinsicCuts a p V → V = U :=
  ((data (P.top a)).factors_iff _).mp
    ((top3 P.syntax₃).product_iff.mp (P.underlying_product s))

def inHistory (h : P.Runs₃ a l) (U : List (E (P.top a) → Bool)) :=
  U.map (fun t => t ∘ P.name h)

theorem history_cuts (h : P.Runs₃ a l) (c : P.intrinsicCuts a p U) :
    P.readsCuts l p (P.inHistory h U) := by
  obtain ⟨s,m,K,r,b,v⟩ := Relabels.flag (P.labels_occurrences h) c
  exact reads_iff.mpr ⟨s,m,K,r,block_classes b,v⟩

theorem history_injective (h : P.Runs₃ a l) : Function.Injective (P.inHistory h) := by
  obtain ⟨g,_,_,r⟩ := Relabels.inverse (P.labels_occurrences h)
  have t (U : List (E (P.top a) → Bool)) : (P.inHistory h U).map (fun a => a ∘ g) = U := by
    rw [inHistory,List.map_map]
    have k : (fun t : E (P.top a) → Bool => (t ∘ P.name h) ∘ g) = id :=
      funext fun f => funext fun x => congrArg f (r x)
    exact (congrArg (fun p => List.map p U) k).trans (List.map_id _)
  exact fun u v e => (t u).symm.trans ((congrArg (fun a => List.map (fun p => p ∘ g) a) e).trans (t v))

theorem history_iff (h : P.Runs₃ a l) (s : StringOf P.T p a) :
    P.intrinsicCuts a p U ↔ P.readsCuts l p (P.inHistory h U) := by
  refine ⟨P.history_cuts h,fun e => ?_⟩
  obtain ⟨V,r,_⟩ := P.intrinsic_exists s
  have k := ((orbitEvents l).equal (reads_iff.mp e) (reads_iff.mp (P.history_cuts h r))).mp rfl
  exact (P.history_injective h k).symm ▸ r

end
end WeakUnits.StrictTower.Globes.Internal.Computad
