module
public import WeakUnits.SquareRows
public import WeakUnits.DivisionOrder

@[expose] public section

/-! # The input and output force incompatible horizontal cuts -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

abbrev width := PathCode.widths Edge

theorem narrow {x y z u v : Piece paths} (h : H x y z) (k : H u v z)
    (e : width.len z = 2) : x = u := by
  apply (width.cut h k ?_).1
  have := width.add h
  have := width.add k
  have := width.pos x
  have := width.pos y
  have := width.pos u
  have := width.pos v
  omega

/-- The only possible split on the input passes through object 2.
The only possible split on the output passes through object 1. -/
theorem seamless : Panel.Seamless word := by
  intro x y h
  obtain ⟨s,t⟩ := h.horizontal
  rw [(left false).vertical.1] at s
  rw [(right false).vertical.2.2] at t
  have u := narrow s (across A (Bhead false)).horizontal.1 rfl
  have v := narrow t (across (Ctail false) D).horizontal.2 rfl
  have e : ((piece A).src.tgt) = (piece (Ctail false)).tgt.tgt :=
    calc
      (piece A).src.tgt = x.src.tgt := congrArg Piece.tgt u.symm
      _ = x.tgt.tgt := rfl
      _ = (piece (Ctail false)).tgt.tgt := congrArg Piece.tgt v
  exact (by decide : (2 : Point) ≠ 1) (congrArg Piece.val e)

end
end WeakUnits.Cells.Plane.SquareExample
