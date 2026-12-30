module
public import WeakUnits.DirectHistoryCuts

@[expose] public section

/-! # Theorem 3.2 with the events numbered by any given strict history -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Syntax Words
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {p q : List (TopCells 3 P.T)}
    {l : Steps3 P.syntax₃}
open Rewriting.Marked (Graph precedes)
variable {D F : List (Fin l.length → Bool)}

theorem trivial_cut (h : P.Runs₃ a l) (s : StringOf P.T p a) (g : P.readsCuts l p D) :
    p = [a] ↔ D = [] := by
  have v := (orbitEvents l).trivial_iff (reads_iff.mp g)
  have e : P.factorClasses [a] = [orbit l] :=
    congrArg (fun b => [b]) (presents_as_orbit (P.presents_history h))
  have k : ¬ Identity P.T a := by
    intro i
    obtain rfl := (P.empty_word h).mp i
    have b := (reads_iff.mp g)
    obtain ⟨t,K,u,r⟩ := (orbitEvents []).matches_factors b
    have w := (orbit_eq.mp u).locked.length
    exact r.nonempty.1 (List.length_eq_zero_iff.mp w.symm)
  exact (Iff.intro (fun m => (congrArg P.factorClasses m).trans e)
    (fun r => P.classes_injective s (.one k) (r.trans e.symm))).trans v

structure Ordered (a : TopCells 3 P.T) (l : Steps3 P.syntax₃) : Prop where
  strict : (∀ i, ¬ precedes l i i) ∧ (∀ i j k, precedes l i j → precedes l j k → precedes l i k)
  idle : Identity P.T a ↔ ∀ _ : Fin l.length, False
  histories : ∀ k, P.Runs₃ a k ↔ ∃ w, Rewriting.Marked.Graph l k w ∧ ∀ v, Rewriting.Marked.Graph l k v → v = w
  linear : ∀ w, (List.finRange l.length).Perm w ∧ Orders.Extends (precedes l) w ↔
    ∃ k, Rewriting.Marked.Graph l k w ∧ ∀ m, Rewriting.Marked.Graph l m w → m = k
  adjacent : ∀ s t i j k, Rewriting.Marked.Graph l k (s ++ i::j::t) →
    ((∃ m, Rewriting.Marked.Graph l m (s ++ j::i::t) ∧ Adjacent ExchangePair (s.length+1) k m) ↔
      ¬ precedes l i j ∧ ¬ precedes l j i)
  cuts : ∀ p, StringOf P.T p a → ∃ D, P.readsCuts l p D ∧ flags (precedes l) D ∧
    (p = [a] ↔ D = []) ∧ ∀ F, P.readsCuts l p F → F = D
  onto : ¬ Identity P.T a → ∀ D, flags (precedes l) D →
    ∃ p, StringOf P.T p a ∧ P.readsCuts l p D ∧
      ∀ q, StringOf P.T q a → P.readsCuts l q D → q = p
  refinement : ∀ p q D F, StringOf P.T p a → StringOf P.T q a →
    P.readsCuts l p D → P.readsCuts l q F →
      (Finer (model3 P.syntax₃) (P.top a).val (P.underlyingTerms p) (P.underlyingTerms q) ↔
        D.Sublist F)

theorem chosen_order (h : P.Runs₃ a l) : P.Ordered a l := by
  refine ⟨Rewriting.Marked.strict_order l,?_,?_,Rewriting.Marked.linearization l,
    fun _ _ _ _ _ => executable,?_,fun k _ => P.string_of_ideal h k,
    fun _ _ _ _ => P.cuts_refine h⟩
  · rw [P.empty_word h]
    exact ⟨by rintro rfl i; exact Fin.elim0 i,fun v =>
      Classical.byContradiction (fun t => v ⟨0,List.length_pos_iff.mpr t⟩)⟩
  · exact fun k => (P.history_class h k).trans (orbit_iff.trans (Rewriting.Marked.intrinsic l k))
  intro p s
  obtain ⟨D,w,t⟩ := P.ideal_of_string h s
  exact ⟨D,w,P.flag_of_cuts w,P.trivial_cut h s w,t⟩

end
end WeakUnits.StrictTower.Globes.Internal.Computad
