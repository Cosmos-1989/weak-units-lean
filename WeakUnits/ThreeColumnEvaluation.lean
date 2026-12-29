module
public import WeakUnits.HorizontalInternalCells

@[expose] public section

/-! # The total and the middle restriction of a three-column string -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

variable {A : Enriched V} {a b c d : A.Obj}

open Interval.Enriched

def entire (x : (theta n).Obj) : Hom (susp x) (rep x 3) :=
  ray (allId x 3) 0 3 (by decide) (Nat.le_refl 3)

def central (x : (theta n).Obj) : Hom (susp x) (rep x 3) :=
  ray (allId x 3) 1 2 (by decide) (Nat.le_succ 2)

variable {B : Interval.Enriched (theta n)}

theorem middle_at (t : B.Panel (rep x 3)) :
    arrowAt B (t.res (central x)) = t.col (1 : Fin 3) :=
  (ray_at t (allId x 3) _ _ _ _).trans
    ((t.edge (allId x 3) (1 : Fin 3)).trans (B.hom.ident _))

theorem total_at (t : B.Panel (rep x 3)) :
    arrowAt B (t.res (entire x)) =
      B.mul (t.col (0 : Fin 3)) (B.mul (t.col (1 : Fin 3)) (t.col (2 : Fin 3))) := by
  let u := allId x 3
  have a (j : Fin 3) : (t.along u).edge j = t.col j := (t.edge _ _).trans (B.hom.ident _)
  have q : (t.along u).part 1 3 (by decide) (Nat.le_refl 3) =
      B.mul (t.col (1 : Fin 3)) (t.col (2 : Fin 3)) :=
    ((t.along u).join 1 2 3 (by decide) (by decide) (Nat.le_refl 3)).2.symm.trans
      (both B.mul (a 1) (a 2))
  exact (ray_at t u _ _ _ _).trans
    (((t.along u).join 0 1 3 (by decide) (by decide) (Nat.le_refl 3)).2.symm.trans
      (both B.mul (a 0) q))

theorem total_shape : (Reduction.top 3).r.map Rewriting.Computad.HorizontalScreen.row.total =
    entire (disk 2 1) := by
  refine Hom.ext (arrow_ext rfl rfl) ?_
  intro i j _ _
  exact (Reduction.top 2).r.ident _

theorem middle_shape : (Reduction.top 3).r.map Rewriting.Computad.HorizontalScreen.row.middle =
    central (disk 2 1) := by
  refine Hom.ext (arrow_ext rfl rfl) ?_
  intro i j _ _
  exact (Reduction.top 2).r.ident _

end
end WeakUnits.StrictTower.Globes
