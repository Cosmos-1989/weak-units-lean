module
public import WeakUnits.SquareStrings

@[expose] public section

/-! # Integer tests on all subdivisions of the cell in Example 10.2 -/
namespace WeakUnits.Cells.Plane.SquareExample.Check
open Native Band
noncomputable section
open Panel Tiling
variable {x : Word}

def segmentValue (d : Corners x) (c : StringOf x → StringOf x → Int) (i k : Bool) :=
  c (d.l k) (d.t i k) - c (d.r i) (d.t i k)

def around (d : Corners x) (c : StringOf x → StringOf x → Int) :=
  segmentValue d c false false - segmentValue d c false true +
    (segmentValue d c true true - segmentValue d c true false)

def Additive (c : StringOf x → StringOf x → Int) :=
  ∀ a b d, ColumnRefines a b → ColumnRefines b d → c a d = c a b + c b d

theorem closed (d : Corners x) (f : StringOf x → Int) :
    around d (fun a b => f b - f a) = 0 := by
  simp only [around,segmentValue]
  omega

theorem heights (a : StringOf word) : a.len = 2 ∨ a.len = 3 := by
  obtain ⟨s,rfl⟩ := line_onto a
  change s.shape.outer.len = 2 ∨ s.shape.outer.len = 3
  have := size s
  omega

theorem short {a b c : StringOf word} (p : ColumnRefines a b) (q : ColumnRefines b c) :
    a = b ∨ b = c := by
  obtain ⟨r,rfl⟩ := line_onto a
  obtain ⟨s,rfl⟩ := line_onto b
  obtain ⟨t,rfl⟩ := line_onto c
  exact Or.imp (congrArg line) (congrArg line)
    (flat ((line_refines r s).mp p) ((line_refines s t).mp q))

def liftCost (a b : StringOf word) : Int :=
  cost (line_onto a).choose (line_onto b).choose

theorem lift_line (a b : Vertex) : liftCost (line a) (line b) = cost a b := by
  unfold liftCost
  rw [line_injective (line_onto (line a)).choose_spec,
    line_injective (line_onto (line b)).choose_spec]

theorem additive : Additive liftCost := by
  intro a b d p q
  rcases short p q with rfl|rfl
  · unfold liftCost
    rw [idle,Int.zero_add]
  unfold liftCost
  rw [idle,Int.add_zero]

theorem once : around points liftCost = 1 := by
  simp only [around,segmentValue,points,lift_line,cost_l,cost_r]
  decide

end
end WeakUnits.Cells.Plane.SquareExample.Check
