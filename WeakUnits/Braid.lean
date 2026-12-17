module
public import WeakUnits.SquareSwaps

@[expose] public section

/-! # The two braid routes through a cube have identical endpoints -/
namespace WeakUnits.Rewriting

namespace Triple
inductive Axis where | x | y | z
open Axis

def pick {α : Type} (a b c : α) : Axis → α
  | x => a
  | y => b
  | z => c

variable {P : Rules} {Z : Three P} (C : Cube Z Axis)

noncomputable def X (b c : Bool) := C.edge (pick false b c) x
noncomputable def Y (a c : Bool) := C.edge (pick a false c) y
noncomputable def Zed (a b : Bool) := C.edge (pick a b false) z

theorem xy (c : Bool) :
    Swap (X C false c) (Y C true c) (Y C false c) (X C true c) :=
  C.rectangle (show x ≠ y by intro h; cases h) (fun a b => pick a b c)
    (fun _ _ => rfl) (fun _ _ => rfl) (by intro a b k h g; cases k <;> first | rfl | contradiction)

theorem xz (b : Bool) :
    Swap (X C b false) (Zed C true b) (Zed C false b) (X C b true) :=
  C.rectangle (show x ≠ z by intro h; cases h) (fun a c => pick a b c)
    (fun _ _ => rfl) (fun _ _ => rfl) (by intro a b k h g; cases k <;> first | rfl | contradiction)

theorem yz (a : Bool) :
    Swap (Y C a false) (Zed C a true) (Zed C a false) (Y C a true) :=
  C.rectangle (show y ≠ z by intro h; cases h) (fun b c => pick a b c)
    (fun _ _ => rfl) (fun _ _ => rfl) (by intro a b k h g; cases k <;> first | rfl | contradiction)

end Triple
open Triple Triple.Axis

/-- At the vertex just after the middle event, the three incident
actions are the first event outgoing, the second incoming, and the
third outgoing. The first, second and third given swaps identify three
different faces of their common cube. -/
theorem Swap.braid {P : Rules} {Z : Three P} {a b c d e f g h i : Action Z}
    (u : Swap a b d e) (v : Swap e c f g) (w : Swap d f h i) :
    ∃ j k l, Swap b c j k ∧ Swap a j h l ∧ Swap l k i g := by
  let act := pick e d f
  let s := pick false true false
  have meet : ∀ t, (act t).atSide (s t) = d.atSide true := by
    intro t
    cases t with
    | x => exact u.reverse.middle.meet.symm
    | y => rfl
    | z => exact w.middle.meet.symm
  have pairs : ∀ p q, p ≠ q → Compatible (act p) (s p) (act q) (s q) := by
    intro p q ne
    cases p <;> cases q
    · contradiction
    · exact u.reverse.middle.symm
    · exact v.start
    · exact u.reverse.middle
    · contradiction
    · exact w.middle
    · exact v.start.symm
    · exact w.middle.symm
    · contradiction
  obtain ⟨C,_,m,_⟩ := Cube.assemble _ act s meet pairs
  have me : X C true false = e := m x
  have md : Y C false false = d :=
    (C.edge_congr y (s := pick false false false) (t := s)
      (by intro i ne; cases i <;> first | rfl | contradiction)).trans (m y)
  have mf : Zed C false true = f := m z
  have axy := xy C false
  have axz := xz C true
  have ayz := yz C false
  rw [md,me] at axy
  rw [me,mf] at axz
  rw [md,mf] at ayz
  obtain ⟨rfl,rfl⟩ := axy.reverse.unique u.reverse
  obtain ⟨rfl,rfl⟩ := axz.start_unique v
  obtain ⟨rfl,rfl⟩ := ayz.unique w
  exact ⟨_,_,_,yz C true,xz C false,xy C true⟩

/-- For the other braid word the common vertex comes after the
first and third events. Here two of the three actions are incoming. -/
theorem Swap.other_braid {P : Rules} {Z : Three P} {a b c j k l g h i : Action Z}
    (u : Swap b c j k) (v : Swap a j h l) (w : Swap l k i g) :
    ∃ d e f, Swap a b d e ∧ Swap e c f g ∧ Swap d f h i := by
  let act := pick l k j
  let s := pick true false true
  have meet : ∀ t, (act t).atSide (s t) = k.atSide false := by
    intro t
    cases t with
    | x => exact w.middle.meet
    | y => rfl
    | z => exact u.reverse.middle.meet
  have pairs : ∀ p q, p ≠ q → Compatible (act p) (s p) (act q) (s q) := by
    intro p q ne
    cases p <;> cases q
    · contradiction
    · exact w.middle
    · exact v.finish
    · exact w.middle.symm
    · contradiction
    · exact u.reverse.middle.symm
    · exact v.finish.symm
    · exact u.reverse.middle
    · contradiction
  obtain ⟨C,_,m,_⟩ := Cube.assemble _ act s meet pairs
  have ml : X C false true = l :=
    (C.edge_congr x (s := pick false false true) (t := s)
      (by intro i ne; cases i <;> first | rfl | contradiction)).trans (m x)
  have mk : Y C true true = k := m y
  have mj : Zed C true false = j :=
    (C.edge_congr z (s := pick true false false) (t := s)
      (by intro i ne; cases i <;> first | rfl | contradiction)).trans (m z)
  have axy := xy C true
  have axz := xz C false
  have ayz := yz C true
  rw [ml,mk] at axy
  rw [mj,ml] at axz
  rw [mj,mk] at ayz
  obtain ⟨rfl,rfl⟩ := axy.unique w
  obtain ⟨rfl,rfl⟩ := axz.finish_unique v
  obtain ⟨rfl,rfl⟩ := ayz.reverse.unique u.reverse
  exact ⟨_,_,_,xy C false,xz C true,yz C false⟩

end WeakUnits.Rewriting
