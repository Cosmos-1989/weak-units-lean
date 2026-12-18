module
public import WeakUnits.BlockEdges

@[expose] public section

/-! # The partition of all edges of a repeated ordinal -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Repetition (Term CatAt shape arrow leg top)
variable {d : Nat} (x : Vtx d → Nat)

/-- The initial vertex of each elementary edge of the expanded ordinal. -/
def address : IndexAt x → Nat
  | .inl p => offset x p.1.val + p.2.val
  | .inr j => offset x j.val + x j.castSucc

theorem located (e : IndexAt x) : address x e = (locateEdge x e).val := by
  cases e <;> rfl

/-- The two types of edges partition the new ordinal, including zero repetitions. -/
theorem edge_partition :
    (∀ e, address x e < length x) ∧
    ∀ i : Nat, i < length x → ∃ e, address x e = i ∧ ∀ u, address x u = i → u = e := by
  constructor
  · intro e
    rw [located]
    exact (locateEdge x e).isLt
  intro i h
  obtain ⟨e,w⟩ := edge_onto x ⟨i,h⟩
  have p : address x e = i := (located x e).trans (congrArg Fin.val w)
  refine ⟨e,p,fun u r => edge_one x (Fin.ext ?_)⟩
  exact (located x u).symm.trans (r.trans (p.symm.trans (located x e)))

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
