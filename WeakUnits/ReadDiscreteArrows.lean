module
public import WeakUnits.WrittenAntichains

@[expose] public section

/-! # Exactly the scripts representing a given enlarged two-arrow -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

theorem free_of_discrete {a : Cell3 Z} (l : Realizes p a) (d : a.Discrete) : Free p :=
  ((Marked.discrete_iff _).mp (d _ l.rep)).of_plain (nd_number _) (all_number _)
    (plain_number _)

variable [DecidableEq I] {z : Cell Z.enlarged}

theorem reads_expansion_iff :
    Reads z x p ↔ (raiseArrow z).val.src = x ∧ Realizes p (raiseArrow z).val := by
  constructor
  · rintro ⟨e,C,g,h,l⟩
    have c := (follows_iff C _).mp l
    rw [← (draws_iff C z).mp g,raise_flat]
    refine ⟨(starts_iff C).mp h,e,C.path _ e,C.eval_path e,?_⟩
    exact congrArg plain c
  rintro ⟨rfl,l⟩
  obtain ⟨C,v,s,_⟩ :=
    (free_of_discrete l (raiseArrow z).property).reconstruct l.enum l.runs
  have a : C.eval = (raiseArrow z).val := by
    obtain ⟨u,e,t⟩ := l.rep
    rw [e] at v ⊢
    apply (C.eval_iff l.enum).mpr
    refine ⟨v,?_⟩
    rw [t,← s]
    exact .refl _
  have c : C.flat = z := by
    rw [← flatten_eval C C.discrete,← flatten_raise z]
    exact congrArg flatten (Subtype.ext a)
  exact ⟨l.enum,C,(draws_iff _ _).mpr c,(starts_iff _).mpr v,(follows_iff _ _).mpr s.symm⟩

theorem expands (z : Cell Z.enlarged) :
    ∃ (n : Nat) (x : Cell P) (p : Script Z (Fin n)), Reads z x p := by
  obtain ⟨n,p,h⟩ := exists_script (raiseArrow z).val
  exact ⟨n,_,p,reads_expansion_iff.mpr ⟨rfl,h⟩⟩

theorem Reads.valid (t : Reads z x p) :
    (∃ y, Executes x p y) ∧ ∀ i j, ¬ Earlier p i j := by
  obtain ⟨rfl,h⟩ := reads_expansion_iff.mp t
  rw [earlier_eq]
  exact ⟨⟨_,executes_iff.mpr h.runs⟩,h.discrete_iff.mp (raiseArrow z).property⟩

end WeakUnits.Rewriting.Syntax
