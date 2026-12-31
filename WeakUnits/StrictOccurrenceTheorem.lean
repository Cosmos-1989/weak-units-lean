module
public import WeakUnits.HistoryChangeOfNames

@[expose] public section

/-! # Theorem 3.2 on the same occurrence set as Lemmas 3.3 and 4.1 -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Computad.Occurrences Rewriting.Syntax Words Cutting
open Rewriting.Marked (Graph precedes)
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {l k : Steps3 P.syntax₃}
variable {p q : List (TopCells 3 P.T)} {U V : List (E (P.top a) → Bool)}

open Factorizations

/-- A single event order for a strict cell. The strings here use the
operations in the supplied strict three-category. Empty histories are
allowed, but factors of a positive string must be nonidentities. -/
structure OccurrenceOrder (a : TopCells 3 P.T) : Prop where
  order : Schedule (P.top a)
  idle : Identity P.T a ↔ ∀ _ : E (P.top a), False
  exists_history : ∃ l, P.Runs₃ a l
  histories : ∀ k, P.Runs₃ a k ↔
    ∃ w, run (P.top a) w k ∧ ∀ u, run (P.top a) u k → u = w
  numbered : ∀ l (h : P.Runs₃ a l), P.Ordered a l ∧
    Function.Injective (P.name h) ∧ Function.Surjective (P.name h) ∧
    (∀ i j, R (P.top a) (P.name h i) (P.name h j) ↔ precedes l i j) ∧
    (∀ w m, Rewriting.Marked.Graph l m w ↔ run (P.top a) (w.map (P.name h)) m) ∧
    ∀ p, StringOf P.T p a → ∀ U,
      P.intrinsicCuts a p U ↔ P.readsCuts l p (P.inHistory h U)
  strings : ∀ p, StringOf P.T p a → ∃ U, P.intrinsicCuts a p U ∧ Chain (R (P.top a)) U ∧
    (p = [a] ↔ U = []) ∧ ∀ V, P.intrinsicCuts a p V → V = U
  chains : ¬ Identity P.T a → ∀ U, Chain (R (P.top a)) U ↔
    ∃ p, StringOf P.T p a ∧ P.intrinsicCuts a p U ∧
      ∀ q, StringOf P.T q a → P.intrinsicCuts a q U → q = p
  refinement : ∀ p q U V, P.intrinsicCuts a p U → P.intrinsicCuts a q V →
    (Finer (model3 P.syntax₃) (P.top a).val (P.underlyingTerms p) (P.underlyingTerms q) ↔
      U.Sublist V)

theorem occurrence_order (a : TopCells 3 P.T) : P.OccurrenceOrder a := by
  obtain ⟨s,t,_⟩ := P.theorem_3_2 a
  refine ⟨s,(P.old_identity _).symm.trans (P.idle a),P.history_exists a,t,?_,?_,
    fun h _ => P.intrinsic_chain h,fun _ _ _ _ => P.intrinsic_refinement⟩
  · intro l h
    exact ⟨P.chosen_order h,(P.name_bijective h).1,(P.name_bijective h).2,
      P.name_order h,P.name_graph h,fun _ t _ => P.history_iff h t⟩
  · intro p u
    obtain ⟨U,c,d⟩ := P.intrinsic_exists u
    exact ⟨U,c,(data (P.top a)).matches_chain c,P.intrinsic_trivial u c,d⟩

end
end WeakUnits.StrictTower.Globes.Internal.Computad
