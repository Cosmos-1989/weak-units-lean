module
public import WeakUnits.StrictPlaneVertices
public import WeakUnits.StrictLowerBoundaries
public import WeakUnits.PlanarTriangleTests

@[expose] public section

/-! # An arbitrary strict plane chart recovers both multiplication graphs -/
namespace WeakUnits.StrictTower.Globes.Planes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Rewriting.Computad
noncomputable section
variable {A B : Two.Obj} {I : Type} {R : Rewriting.Rules}
    {Z : Rewriting.Three R} {D : Rewriting.Computad Z}

theorem triangle_meets {C : Cat} {K : SetPre (wreath C)} {x : C.Obj}
    {a b c : K.obj (susp x)} (h : Triangle K x a b c) :
    dst K (x := x) a = src K (x := x) b := by
  obtain ⟨t,rfl,rfl,rfl⟩ := h
  refine (K.comp (target x) (leg x .fst) t).trans ?_
  refine Eq.trans ?_ (K.comp (source x) (leg x .snd) t).symm
  exact congrArg (fun f => K.res f t) (point_one rfl)

namespace Chart
variable {K : SetPre (theta 2)} (X : Chart K)
    {u v w : TopCells 2 X.obj} {p q r : K.obj (disk 2 2)}

theorem row_label (h : axis₀ 1 X.obj u v w) :
    Triangle (C := theta 1) K inner₁ (X.label 2 u) (X.label 2 v) (X.label 2 w) :=
  (axis₀_triangle 1 h).map X.iso.inv

theorem stack_label (h : axis₁ 0 X.obj u v w) :
    Triangle (C := base) (homs (C := theta 1) K) () (X.label 2 u) (X.label 2 v) (X.label 2 w) :=
  (axis₁_triangle 0 h).map (X.iso.inv.pull (suspension (theta 1)))

theorem row_iff (k : StrictSegal (Support.thetaSystem 2) K) :
    axis₀ 1 X.obj (X.cell 2 p) (X.cell 2 q) (X.cell 2 r) ↔
      Triangle (C := theta 1) K inner₁ p q r := by
  constructor
  · intro h
    have e := X.row_label h
    rwa [X.label_cell,X.label_cell,X.label_cell] at e
  intro h
  have m : side 2 0 true X.obj (side 2 1 false X.obj (X.cell 2 p)) =
      side 2 0 false X.obj (side 2 1 false X.obj (X.cell 2 q)) := by
    rw [X.side_cell,X.side_cell,X.side_cell,X.side_cell]
    apply congrArg (X.cell 0)
    exact (dst_res (K := K) (face 1 0 false) p).trans
      ((triangle_meets h).trans (src_res (K := K) (face 1 0 false) q).symm)
  obtain ⟨a,f⟩ := row_inside m
  have s := X.row_label f
  rw [X.label_cell,X.label_cell] at s
  have e : a = X.cell 2 r := (X.cell_label 2 a).symm.trans
    (congrArg (X.cell 2) (s.unique h (spine (S := Support.thetaSystem 1) k)))
  exact e ▸ f

theorem stack_iff (k : StrictSegal (Support.thetaSystem 2) K) :
    axis₁ 0 X.obj (X.cell 2 p) (X.cell 2 q) (X.cell 2 r) ↔
      Triangle (C := base) (homs (C := theta 1) K) () p q r := by
  constructor
  · intro h
    have e := X.stack_label h
    rwa [X.label_cell,X.label_cell,X.label_cell] at e
  intro h
  have m : side 2 1 true X.obj (X.cell 2 p) = side 2 1 false X.obj (X.cell 2 q) := by
    rw [X.side_cell,X.side_cell]
    exact congrArg (X.cell 1) (triangle_meets h)
  obtain ⟨a,f⟩ := within_exists m
  have s := X.stack_label f
  rw [X.label_cell,X.label_cell] at s
  have e : a = X.cell 2 r := (X.cell_label 2 a).symm.trans
    (congrArg (X.cell 2) (s.unique h
      (spine (S := Support.thetaSystem 0) (hom_strict (theta_constant 1) k))))
  exact e ▸ f

end Chart

end
end WeakUnits.StrictTower.Globes.Planes
