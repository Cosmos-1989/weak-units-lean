module
public import WeakUnits.SquareEvaluation

@[expose] public section

/-! # No nonzero multiple of the alternating path is the boundary of integer triangles -/
namespace WeakUnits.Cells.Plane.SquareExample.Check
open Native Band
noncomputable section
open Panel Tiling
variable {x : Word}

structure Face (x : Word) where
  a : StringOf x
  b : StringOf x
  d : StringOf x
  left : ColumnRefines a b
  right : ColumnRefines b d

def boundary (c : StringOf x → StringOf x → Int) : List (Int × Face x) → Int
  | [] => 0
  | (m,t) :: u => m * (c t.b t.d - c t.a t.d + c t.a t.b) + boundary c u

def Bounds (d : Corners x) (n : Int) :=
  ∃ u : List (Int × Face x), ∀ c, n * around d c = boundary c u

theorem vanishes {c : StringOf x → StringOf x → Int} (h : Additive c)
    (u : List (Int × Face x)) : boundary c u = 0 := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    rcases t with ⟨m,t⟩
    have e : c t.b t.d - c t.a t.d + c t.a t.b = 0 := by
      rw [h _ _ _ t.left t.right]
      omega
    rw [boundary,e,Int.mul_zero,ih,Int.zero_add]

theorem no_multiple {d : Corners x} {c : StringOf x → StringOf x → Int}
    (h : Additive c) (w : around d c = 1) (n : Int) : Bounds d n ↔ n = 0 := by
  constructor
  · rintro ⟨u,s⟩
    have e := s c
    rwa [w,Int.mul_one,vanishes h] at e
  rintro rfl
  exact ⟨[],fun _ => Int.zero_mul _⟩

theorem collapsed (d : Corners x)
    (h : ∀ a b e : StringOf x, ColumnRefines a b → ColumnRefines b e → a = b ∨ b = e)
    (n : Int) :
    Bounds d n ↔ ∀ c : StringOf x → StringOf x → Int, (∀ s, c s s = 0) → n * around d c = 0 := by
  constructor
  · rintro ⟨u,s⟩ c g
    rw [s]
    apply vanishes
    intro a b e i j
    rcases h a b e i j with rfl|rfl
    · rw [g,Int.zero_add]
    rw [g,Int.add_zero]
  intro s
  let fix (c : StringOf x → StringOf x → Int) := fun a b => c a b - c b b
  have k (c) := s (fix c) (fun _ => Int.sub_self _)
  refine ⟨[],fun c => ?_⟩
  have v : around d (fix c) = around d c := by
    simp only [around,segmentValue,fix]
    omega
  rw [← v,k]
  rfl

end
end WeakUnits.Cells.Plane.SquareExample.Check
