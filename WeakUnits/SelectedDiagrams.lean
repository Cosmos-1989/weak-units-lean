module
public import WeakUnits.UntouchedWires

@[expose] public section

/-! # Planar terms generated without inserting identities are full -/
namespace WeakUnits.Rewriting
variable {P : Rules} {l k : History P} {x y : Word P} {i j : Nat}

theorem Run.keeps_positive (h : Run x l y) (p : x ≠ []) : y ≠ [] := by
  induction h with
  | nil => exact p
  | @cons x y a l _ _ ih => exact ih a.dst_ne

theorem Run.first_positive (h : Run x l y) (p : l ≠ []) : x ≠ [] := by
  cases h with
  | nil => exact (p rfl).elim
  | @cons _ _ a _ k _ => exact k.symm ▸ a.src_ne

theorem Full.box (P : Rules) (i : P.Box) : Full (Path.box P i).src (Path.box P i).steps := by
  refine ⟨List.cons_ne_nil _ _,?_⟩
  intro r hr t u
  rw [Path.src_box] at hr
  cases u with
  | cons b _ =>
    change (r < 0 ∧ _) ∨ ∃ k, r = 0 + (P.input i).length + k ∧ _ at b
    rcases b with ⟨_,_⟩|⟨_,_,_⟩ <;> omega

namespace Cell

def UsesAll (a : Cell P) := ∃ p : Path P, a = ofPath p ∧ Full p.src p.steps

theorem uses_iff {p : Path P} : (ofPath p).UsesAll ↔ Full p.src p.steps := by
  refine ⟨?_,fun h => ⟨p,rfl,h⟩⟩
  rintro ⟨q,h,k⟩
  have g := eq.mp h
  exact (full_exchange p.runs g.2).mpr (g.1.symm ▸ k)

inductive Selected : Cell P → Prop where
  | box (i : P.Box) : Selected (Cell.box P i)
  | tensor {a b : Cell P} : Selected a → Selected b → Selected (a.tensor b)
  | seq {a b : Cell P} : a.dst = b.src → Selected a → Selected b → Selected (a.seq b)

variable {a b : Cell P}

theorem Selected.full (h : Selected a) : a.UsesAll := by
  induction h with
  | box i => exact ⟨Path.box _ i,rfl,Full.box P i⟩
  | tensor _ _ x y =>
    obtain ⟨p,rfl,u⟩ := x
    obtain ⟨q,rfl,v⟩ := y
    exact ⟨p.tensor q,rfl,u.tensor v⟩
  | seq h _ _ x y =>
    obtain ⟨p,rfl,u⟩ := x
    obtain ⟨q,rfl,_⟩ := y
    exact ⟨p.seq q h,seq_mk _ _ h,u.seq h⟩

theorem Selected.rep {p : Path P} (h : Selected (ofPath p)) : Full p.src p.steps :=
  uses_iff.mp h.full

theorem Selected.positive (h : Selected a) : a.src ≠ [] ∧ a.dst ≠ [] := by
  obtain ⟨p,rfl,u⟩ := h.full
  have t := p.runs.first_positive u.1
  exact ⟨t,p.runs.keeps_positive t⟩

end Cell
end WeakUnits.Rewriting
