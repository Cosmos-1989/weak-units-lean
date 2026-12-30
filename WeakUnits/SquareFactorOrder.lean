module
public import WeakUnits.OrbitFlags

@[expose] public section

/-! # Theorem 3.2 on the square quotient with one simultaneous order -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders
variable {P : Rules} {Z : Three P}

/-- One order gives the histories, the adjacent exchanges and all
factorizations with their refinement order. For a composable input
word every nonempty block determines both endpoints. -/
theorem factor_order (l : List (Action Z)) :
    ∃ (R : Fin l.length → Fin l.length → Prop)
      (H : List (Fin l.length) → List (Action Z) → Prop),
      (∀ i, ¬ R i i) ∧ (∀ i j k, R i j → R j k → R i k) ∧
      (l = [] ↔ ∀ _ : Fin l.length, False) ∧ H (List.finRange l.length) l ∧
      (∀ w k, H w k → orbit l k ∧ (List.finRange l.length).Perm w ∧ Orders.Extends R w) ∧
      (∀ k, orbit l k ↔ ∃ w, H w k ∧ ∀ v, H v k → v = w) ∧
      (∀ w, (List.finRange l.length).Perm w ∧ Orders.Extends R w ↔
        ∃ k, H w k ∧ ∀ m, H w m → m = k) ∧
      (∀ s t i j k, H (s ++ i::j::t) k →
        ((∃ m, H (s ++ j::i::t) m ∧ Adjacent ExchangePair (s.length+1) k m) ↔
          ¬ R i j ∧ ¬ R j i)) ∧
      (∀ p D, reads H p D → decomposes l p ∧ flags R D ∧ (p = [orbit l] ↔ D = [])) ∧
      (∀ p, decomposes l p ↔ ∃ D, reads H p D ∧ ∀ F, reads H p F → F = D) ∧
      (l ≠ [] → ∀ D, flags R D ↔ ∃ p, reads H p D ∧ ∀ q, reads H q D → q = p) ∧
      (∀ p q D F, reads H p D → reads H q F → (refines l p q ↔ D.Sublist F)) := by
  let M := orbitEvents l
  refine ⟨M.rel,M.run,M.irr,M.trans,?_,?_,?_,?_,Marked.linearization l,?_,?_,
    list_iff l,fun h => flags_iff h,fun _ _ _ _ => sublist_iff⟩
  · constructor
    · rintro rfl i
      exact Fin.elim0 i
    exact fun h => Classical.byContradiction fun t => h ⟨0,List.length_pos_iff.mpr t⟩
  · exact ⟨Marked.number l,.refl _,Marked.plain_number _,Marked.labels_number _⟩
  · intro w k r
    exact ⟨orbit_iff.mpr (orbit_eq.mp (M.valid.mpr ⟨w,r⟩)),M.orders r⟩
  · intro k
    exact orbit_iff.trans (Marked.intrinsic l k)
  · exact fun _ _ _ _ _ => executable
  intro p D h
  have r := reads_iff.mp h
  exact ⟨decomposes_iff.mpr (M.matches_factors r),M.matches_chain r,M.trivial_iff r⟩

end WeakUnits.Rewriting.Syntax
