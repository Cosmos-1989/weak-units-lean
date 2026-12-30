module
public import WeakUnits.StrictAxisTranslation

@[expose] public section

/-! # Recovering the two-dimensional ends from a labelled three-globe -/
namespace WeakUnits.Rewriting
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Interval Interval.Enriched Interval.Stack Strict3
noncomputable section
variable {P : Rules} {Z : Three P} {D : Computad Z}

open StrictTower.Globes (face)
open Interval.Enriched.Boundary (Based)

namespace Columns

theorem point_eq {B : Type} {A : Category B} (p q : Chain A 0) :
    p = q ↔ p.vertex 0 (Nat.zero_le _) = q.vertex 0 (Nat.zero_le _) :=
  ⟨by rintro rfl; rfl,fun h => Chain.eq_edge (fun i => Fin.elim0 i) h⟩

theorem at_point {B : Type} {A : Category B} (p : Chain A 1) (e : Bool) :
    (show Chain A 0 from (Interval.ordinary A).res (face 1 0 e) p).vertex 0 (Nat.zero_le _) =
      if e then A.dst p.total else A.src p.total := by
  cases e
  · exact p.total_src.symm
  · exact p.total_dst.symm

end Columns

namespace Strict3.Sheet
variable {E : Type} {M : Strict3 E}

def point (p : M.Sheet (disk 3 2)) : Chain M.direct 0 :=
  arrowAt M.inside (arrowAt M.outside p)

theorem point_inj : Function.Injective (point (M := M)) :=
  fun _ _ h => arrow_one M.outside (arrow_one M.inside h)

theorem point_res (p : M.Sheet (topGlobe 3).obj) (e : Bool) :
    point (p.pull (face 3 2 e)) = (Interval.ordinary M.direct).res (face 1 0 e) p.col₂ :=
  (congrArg (arrowAt M.inside (x := (theta 1).pt))
    (at_up M.outside p (face 2 1 e))).trans (at_up M.inside p.col₁ (face 1 0 e))

theorem point_value (p : M.Sheet (topGlobe 3).obj) (e : Bool) :
    (point (p.pull (face 3 2 e))).vertex 0 (Nat.zero_le _) =
      if e then M.direct.dst p.principal else M.direct.src p.principal := by
  rw [point_res,p.second_column]
  exact Columns.at_point p.col₂ e

end Strict3.Sheet

namespace Computad
def ends (p : D.Globe₃) (e : Bool) : Cell P :=
  if e then p.principal.val.dst else p.principal.val.src

theorem sides_eq (p q : D.Globe₃) (e f : Bool) :
    D.nerve₃.res (face 3 2 e) p = D.nerve₃.res (face 3 2 f) q ↔
      p.src = q.src ∧ ends p e = ends q f := by
  have w : p.sheet.pull (face 3 2 e) = q.sheet.pull (face 3 2 f) ↔ ends p e = ends q f := by
    rw [← (Sheet.point_inj (M := strict Z)).eq_iff,Columns.point_eq,
      Sheet.point_value,Sheet.point_value]
    rfl
  refine ⟨fun h => ⟨?_,w.mp (congrArg Based.data h)⟩,fun h => ?_⟩
  · exact congrArg (fun t : D.Face₃ (disk 3 2) => t.src) h
  · exact Based.same (w.mpr h.2) 0 (Nat.zero_le _) h.1

end Computad

end
end WeakUnits.Rewriting
