module
public import WeakUnits.SquareRows

@[expose] public section

/-! # An additive count of crossings of the middle strand -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

def focus : Weight Box where
  onGen
    | .A | .J | .D => 1
    | .C _ | .B _ => 0

abbrev start (x : Word) : Point := x.wall.wall.src
abbrev stop (x : Word) : Point := x.wall.wall.tgt
def crosses (i j : Point) : Prop := i ≤ 1 ∧ 2 ≤ j
def spans (x : Word) : Prop := crosses (start x) (stop x)

variable {x y z : Word}

theorem adjacent (p : H x y z) :
    start z = start x ∧ stop x = start y ∧ stop z = stop y :=
  let h := p.horizontal.1.line
  ⟨congrArg (fun a : Piece (objects Point) => (a.val : Point)) h.1,
    congrArg (fun a : Piece (objects Point) => (a.val : Point)) h.2.1,
    congrArg (fun a : Piece (objects Point) => (a.val : Point)) h.2.2⟩

theorem together (p : Vt x y z) (s : spans z) : spans x ∧ spans y := by
  let aux (x : Piece paths) := crosses x.wall.src x.wall.tgt
  exact ⟨Eq.mp (congrArg aux p.vertical.1) s,Eq.mp (congrArg aux p.vertical.2.2) s⟩

theorem touches (x : Word) (s : spans x) : 0 < focus.count x := by
  revert s
  apply Tile.induction (F := fun x => spans x → 0 < focus.count x)
  · intro w g h
    rw [Weight.single]
    cases g
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
    · exact False.elim ((by decide : ¬(2 : Point) ≤ 1) h.2)
    · exact False.elim ((by decide : ¬(2 : Point) ≤ 1) h.1)
  · intro x y z p hx hy h
    rw [focus.add p]
    obtain ⟨a,b,c⟩ := adjacent p
    rw [spans,a,c] at h
    by_cases q : stop x ≤ 1
    · exact Nat.add_pos_right _ (hy ⟨b ▸ q,h.2⟩)
    have split : ∀ i : Point, ¬ i ≤ 1 → 2 ≤ i := by decide
    exact Nat.add_pos_left (hx ⟨h.1,split _ q⟩) _
  · intro x y z p hx _ h
    rw [focus.add p]
    exact Nat.add_pos_left (hx (together p h).1) _

theorem covers : spans word := by
  have t : word.src = (first false).src := (left false).vertical.1
  change crosses word.src.wall.src word.src.wall.tgt
  rw [t]
  exact ⟨(by decide : (0 : Point) ≤ 1),(by decide : (2 : Point) ≤ 3)⟩

theorem three : focus.count word = 3 := by
  rw [focus.add (left false)]
  rfl

end
end WeakUnits.Cells.Plane.SquareExample
