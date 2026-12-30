module
public import WeakUnits.ReadDiscreteArrows

@[expose] public section

/-! # Bijectivity on histories modulo square exchange, including identities -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

theorem same_diagram [DecidableEq I] [DecidableEq J] {z w : Cell Z.enlarged}
    (l : Reads z x p) (k : Reads w y q) :
    z = w ↔ x = y ∧ Turns (unnamed p) (unnamed q) := by
  obtain ⟨rfl,g⟩ := reads_expansion_iff.mp l
  obtain ⟨rfl,t⟩ := reads_expansion_iff.mp k
  rw [unnamed_iff]
  constructor
  · rintro rfl
    obtain ⟨a,e,u⟩ := g.rep
    obtain ⟨b,f,v⟩ := t.rep
    rw [← u,← v]
    exact ⟨rfl,(Cell3.eq.mp (e.symm.trans f)).2⟩
  rintro ⟨a,b⟩
  have d : (raiseArrow z).val = (raiseArrow w).val := by
    obtain ⟨i,l,r⟩ := g.rep
    obtain ⟨j,u,v⟩ := t.rep
    rw [l,u] at a ⊢
    exact Cell3.eq.mpr ⟨a,by rw [r,v]; exact b⟩
  exact (flatten_raise z).symm.trans ((congrArg flatten (Subtype.ext d)).trans (flatten_raise w))

theorem antichain [DecidableEq I] (r : Executes x p x') (m : Enumerates (labels p)) :
    (∀ i j, ¬ Earlier p i j) ↔
    ∃ z, Reads z x p ∧ ∀ w, Reads w x p → w = z := by
  refine ⟨fun k => ?_,fun ⟨_,t,_⟩ => t.valid.2⟩
  let a : Path3 Z := ⟨x,x',plain p,executes_iff.mp r⟩
  have g : Realizes p (Cell3.ofPath a) := ⟨m,a,rfl,rfl⟩
  rw [earlier_eq] at k
  let d : DiscreteArrow Z := ⟨Cell3.ofPath a,g.discrete_iff.mpr k⟩
  have e : Reads (flatten d) x p := by
    apply reads_expansion_iff.mpr
    rw [raise_flatten]
    exact ⟨rfl,g⟩
  exact ⟨_,e,fun _ t => (same_diagram t e).mpr ⟨rfl,.done _⟩⟩

end WeakUnits.Rewriting.Syntax
