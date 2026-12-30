module
public import WeakUnits.OrbitOccurrenceOrder

@[expose] public section

/-! # The cut map is a bijection respecting the full refinement order -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders
variable {P : Rules} {Z : Three P}
variable {l k : Steps3 Z} {p q : List (Steps3 Z → Prop)} {K : List Nat}
variable {D F : List (Fin l.length → Bool)}

theorem reads_iff : reads (orbitEvents l).run p D ↔ (orbitEvents l).Matches p D :=
  ⟨fun ⟨w,a,t,h,u,e⟩ => ⟨w,a,t,h,split_iff.mp u,e⟩,
    fun ⟨w,a,t,h,u,e⟩ => ⟨w,a,t,h,split_iff.mpr u,e⟩⟩

theorem list_iff (l : Steps3 Z) (p : List (Steps3 Z → Prop)) :
    decomposes l p ↔ ∃ D, reads (orbitEvents l).run p D ∧
      ∀ F, reads (orbitEvents l).run p F → F = D := by
  simp only [decomposes_iff,reads_iff]
  exact (orbitEvents l).factors_iff p

theorem flags_iff (h : l ≠ []) (D : List (Fin l.length → Bool)) :
    flags (orbitEvents l).rel D ↔ ∃ p, reads (orbitEvents l).run p D ∧
      ∀ q, reads (orbitEvents l).run q D → q = p := by
  simp only [reads_iff]
  have g : (orbitEvents l).base ≠ [] := by
    apply List.length_pos_iff.mp
    change 0 < (List.finRange l.length).length
    simpa using List.length_pos_iff.mpr h
  exact (orbitEvents l).chain_iff g D

theorem sublist_iff (a : reads (orbitEvents l).run p D) (b : reads (orbitEvents l).run q F) :
    refines l p q ↔ D.Sublist F :=
  refines_iff.trans ((orbitEvents l).refinement (reads_iff.mp a) (reads_iff.mp b))

theorem executable {s t : List (Fin l.length)} {i j : Fin l.length}
    (r : (orbitEvents l).run (s ++ i::j::t) k) :
    ((∃ m, (orbitEvents l).run (s ++ j::i::t) m ∧ Adjacent ExchangePair (s.length+1) k m) ↔
      ¬ (orbitEvents l).rel i j ∧ ¬ (orbitEvents l).rel j i) := by
  rw [square_rule]
  constructor
  · rintro ⟨_,h,_⟩
    have f := Flip.after i j s t
    exact ⟨f.reverse.pair ((orbitEvents l).orders h).2,f.pair ((orbitEvents l).orders r).2⟩
  exact fun ⟨a,b⟩ => (orbitEvents l).exchange r a b

end WeakUnits.Rewriting.Syntax
