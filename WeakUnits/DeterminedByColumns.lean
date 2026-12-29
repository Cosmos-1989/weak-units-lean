module
public import WeakUnits.WreathAmalgam

@[expose] public section

/-! # Reading every inner map from a column restriction -/

namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath Rect
open Pasting (Arrow)
noncomputable section

namespace Joining
variable {C : Cat} {W : Wide C} {o x y z : C.Obj}
    {l r : C.hom o x} {p q : C.hom x y} {X Y : Shape C}

theorem read_column (f : Hom X Y) (i : Fin X.len) (j : Fin Y.len)
    (h : Cross f.outer i j) :
    (mul (column X i) f).inner (0 : Fin 1) j h = f.inner i j h :=
  (component (column X i) f (0 : Fin 1) i j (hit_edge i _) h h).trans (C.left _)

theorem by_columns {f g : Hom X Y} (d : 0 < X.len)
    (e : ∀ i, mul (column X i) f = mul (column X i) g) : f = g := by
  refine Hom.ext (Arrow.ext ?_) ?_
  · intro k b
    cases k with
    | zero =>
      exact congrArg (fun h => h.outer.first) (e ⟨0,d⟩)
    | succ k =>
      exact congrArg (fun h => h.outer.last) (e ⟨k,b⟩)
  intro i j u v
  exact (read_column f i j u).symm.trans
    ((Support.Wreath.inner_eq (e i) (0 : Fin 1) j u v).trans (read_column g i j v))

theorem positive_of_columns (f : Hom X Y)
    (e : ∀ i, W.step.has (mul (column X i) f)) : W.step.has f := by
  refine ⟨Increasing.of_hits ?_,?_⟩
  · intro i
    exact (e i).1.hits (0 : Fin 1)
  intro i j h
  rw [← read_column f i j h]
  exact (e i).2 _ _ _

end Joining
end
end WeakUnits.Theta.Positive
