module
public import WeakUnits.LowerTriangleProducts

@[expose] public section

/-! # Typed three-cells and the operations read from the three triangular diagrams -/
namespace WeakUnits.Rewriting
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Interval Interval.Enriched Interval.Stack Strict3
noncomputable section
variable {P : Rules} {Z : Three P} {D : Computad Z}

namespace Computad
variable {a b c : D.Globe₃}

theorem row_product (h : Triangle (C := theta 2) D.nerve₃ (topGlobe 2).obj a b c) :
    Axis.horizontal.lower a.principal.val b.principal.val = c.principal.val :=
  (Strict3.Sheet.horizontal (M := strict Z)
    (p := a.sheet) (q := b.sheet) (t := c.sheet) (h.map (Columns.forget (D.low.space Z)))).symm

theorem column_product (h : Triangle (C := theta 1) (homs (C := theta 2) D.nerve₃)
    (topGlobe 1).obj a b c) :
    Axis.vertical.Fits a.principal.val.src b.principal.val.src ∧
    Axis.vertical.lower a.principal.val b.principal.val = c.principal.val := by
  have u := Strict3.Sheet.vertical (M := strict Z) (p := a.sheet) (q := b.sheet) (t := c.sheet)
    (h.map ((Columns.forget (D.low.space Z)).pull (suspension (theta 2))))
  exact ⟨u.1,u.2.symm⟩

theorem top_product (h : Triangle (C := base)
    (homs (C := theta 1) (homs (C := theta 2) D.nerve₃)) () a b c) :
    a.principal.val.dst = b.principal.val.src ∧
      a.principal.val.seq b.principal.val = c.principal.val :=
  Strict3.Sheet.sequence (M := strict Z) (p := a.sheet) (q := b.sheet) (t := c.sheet)
    (h.map (((Columns.forget (D.low.space Z)).pull (suspension (theta 2))).pull
      (suspension (theta 1))))

end Computad

end
end WeakUnits.Rewriting
