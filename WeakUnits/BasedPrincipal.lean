module
public import WeakUnits.PrincipalWalk

@[expose] public section

/-! # The actual principal arrows and their subdivision fibres -/
namespace WeakUnits.Rewriting
open Interval Enriched Theta Stack Strict3
variable {P : Rules} {Z : Three P}

def Algebra.reads {E} (M : Algebra E) : Reads M.row E where
  word := M.src
  unit _ := M.src_id _
  seq := by rintro a b _ ⟨_,rfl⟩; exact M.src_tensor a b

namespace Computad
variable {C : Computad Z} {X : Stack.Board} {Y : Roof} {i j : C.graph.Obj}

abbrev Face₂ (C : Computad Z) (X : Stack.Board) := C.low.plane.Based X
abbrev Face₃ (C : Computad Z) (X : Roof) := (C.low.space Z).Based X

def Face₂.panel (p : C.Face₂ X) : Label (free P).stack X := p.data
def Face₃.sheet (p : C.Face₃ Y) : (strict Z).Sheet Y := p.data

theorem word₂ (p : Label (free P).stack X) (k) :
    (free P).reads.word (p.base.edge k) = C.low.plane.word (p.col k) :=
  congrArg Cell.src (p.base_edge _)

theorem word₃ (p : (strict Z).Sheet Y) (k) :
    (strict Z).high.reads.word (p.down.base.edge k) = (C.low.space Z).word (p.col k) :=
  (congrArg (strict Z).high.src (p.down.base_edge k)).trans
    ((p.side k).base.total_src.trans ((p.side k).base_vertex _ _))

noncomputable def Face₂.principal (p : C.Face₂ X) : C.Two p.src p.dst :=
  ⟨p.panel.base.total,(free P).reads.walk p _ (word₂ (C := C) p.panel)⟩

noncomputable def Face₃.principal (p : C.Face₃ Y) : C.Top p.src p.dst :=
  ⟨p.sheet.principal,(strict Z).high.reads.walk p _ (word₃ (C := C) p.sheet)⟩

theorem lift₂ (a : C.Two i j) (p : Label (free P).stack X) (h : p.base.total = a.val) :
    ∃ u : C.Face₂ X, u.panel = p ∧ u.src = i ∧ u.dst = j :=
  (free P).reads.lift p _ (word₂ (C := C) p) (i := i) (j := j) (by rw [h]; exact a.property)

theorem lift₃ (a : C.Top i j) (p : (strict Z).Sheet Y) (h : p.principal = a.val) :
    ∃ u : C.Face₃ Y, u.sheet = p ∧ u.src = i ∧ u.dst = j :=
  (strict Z).high.reads.lift p _ (word₃ (C := C) p) (i := i) (j := j)
    (by change C.graph.Walk i (Cell3.src p.principal).src j; rw [h]; exact a.property)

end Computad
end WeakUnits.Rewriting
