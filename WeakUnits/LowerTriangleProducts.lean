module
public import WeakUnits.ColumnTriangle

@[expose] public section

/-! # The three axes of composition from triangles in the nerve -/
namespace WeakUnits.Rewriting
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Interval Interval.Enriched Interval.Stack Strict3
noncomputable section
variable {P : Rules} {Z : Three P} {D : Computad Z}

namespace Columns
variable {B : Type} {A : Category B}

theorem ordinal {p q t : Chain A 1}
    (u : Triangle (C := base) (Interval.ordinary A) () p q t) : A.Seq p.total q.total t.total := by
  obtain ⟨a,rfl,rfl,rfl⟩ := u
  exact (show Chain A 2 from a).join 0 1 2 (Nat.zero_le _) (by decide) (Nat.le_refl _)

end Columns

namespace Strict3.Sheet
variable {E : Type} {M : Strict3 E} {p q t : M.Sheet (topGlobe 3).obj}

abbrev col₁ (p : M.Sheet (topGlobe 3).obj) := p.side (0 : Fin 1)
abbrev col₂ (p : M.Sheet (topGlobe 3).obj) := p.col₁.string (0 : Fin 1)

theorem second_column (p : M.Sheet (topGlobe 3).obj) :
    p.principal = p.col₂.total := p.first_column.trans (p.col₁.base_edge (0 : Fin 1))

theorem vertical (u : Triangle (C := theta 1) (homs (C := theta 2) M.nerve)
    (topGlobe 1).obj p q t) :
    M.high.dst p.principal = M.high.src q.principal ∧
    t.principal = M.high.seq p.principal q.principal := by
  have v : Triangle (C := theta 1) M.inside.nerve (topGlobe 1).obj p.col₁ q.col₁ t.col₁ :=
    u.map (arrowIso M.outside).to
  have w := Columns.binary (A := M.inside) v
  have k : (M.layer .vertical).dst p.col₂.total = (M.layer .vertical).src q.col₂.total := w.1
  have e : t.col₂ = (M.grouped .vertical).mul p.col₂ q.col₂ := w.2
  rw [p.second_column,q.second_column,t.second_column,e]
  exact ⟨k,(M.grouped .vertical).total (p := p.col₂) (q := q.col₂) k⟩

theorem sequence (u : Triangle (C := base)
    (homs (C := theta 1) (homs (C := theta 2) M.nerve)) () p q t) :
    M.direct.Seq p.principal q.principal t.principal := by
  have v : Triangle (C := base) (homs (C := theta 1) M.inside.nerve) () p.col₁ q.col₁ t.col₁ :=
    u.map ((arrowIso M.outside).to.pull (suspension (theta 1)))
  rw [p.second_column,q.second_column,t.second_column]
  exact Columns.ordinal (v.map (arrowIso M.inside).to)

end Strict3.Sheet

end
end WeakUnits.Rewriting
