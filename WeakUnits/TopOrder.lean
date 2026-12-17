module
public import WeakUnits.TopComposition

@[expose] public section

/-! # Factorization by cuts for the two free path quotients -/
namespace WeakUnits.Words
open Factorizations
variable {G C E : Type} {M : Model G C} {a : C}

def Classification (T : Top M) (a : C) (R : E → E → Prop)
    (corr : List C → List (E → Bool) → Prop) : Prop :=
  (∀ p, Product T p a ↔ ∃ u, corr p u ∧ ∀ v, corr p v → v = u) ∧
  (∀ u, Chain R u ↔ ∃ p, corr p u ∧ ∀ q, corr q u → q = p) ∧
  (∀ p u, corr p u → (p = [a] ↔ u = [])) ∧
  (∀ p q u v, corr p u → corr q v → (Finer M a p q ↔ u.Sublist v))

theorem Events.classification (D : Events M a E) [DecidableEq E] (T : Top M)
    (h : 0 < T.count a) : Classification T a D.rel D.Matches := by
  obtain ⟨l,g⟩ := T.rep a
  obtain ⟨s,r⟩ := D.valid.mp g
  have e := ((D.orders r).1.length_eq.trans (D.size r)).trans (T.length g).symm
  have n := List.length_pos_iff.mp (show 0 < D.base.length by rw [e]; exact h)
  exact ⟨fun p => T.product_iff.trans (D.factors_iff p),D.chain_iff n,
    fun _ _ => D.trivial_iff,fun _ _ _ _ => D.refinement⟩

end WeakUnits.Words

namespace WeakUnits.Rewriting
open Words
variable {P : Rules} {Z : Three P}

theorem three_factorizations (p : Path3 Z) (h : 0 < p.steps.length) :
    Classification (top3 Z) (Cell3.ofPath p) (Marked.precedes p.steps)
      (Marked.events p).Matches := (Marked.events p).classification (top3 Z) h

theorem plane_factorizations (p : Path P) (C : Coordinates p.steps) (h : 0 < p.steps.length) :
    Classification (top2 P) (Cell.ofPath p) C.order (planeEvents p C).Matches :=
  (planeEvents p C).classification (top2 P) h

end WeakUnits.Rewriting
