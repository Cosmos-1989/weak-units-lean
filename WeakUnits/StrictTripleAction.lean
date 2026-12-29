module
public import WeakUnits.StrictHorizontalProduct

@[expose] public section

/-! # Naturality of the three-column representation under enriched functors -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

variable {A : Enriched V} {a b c d : A.Obj}

variable {B : Enriched V} (f : Functor A B) (R : Reading D x F)

def Triple.map (t : Triple F A) : Triple F B where
  w := f.obj t.w
  x := f.obj t.x
  y := f.obj t.y
  z := f.obj t.z
  first := F.map (f.hom _ _) t.first
  second := F.map (f.hom _ _) t.second
  third := F.map (f.hom _ _) t.third

include R in
theorem horizontal_map (p : Pairing F) (s : F.obj (A.hom a b)) (t : F.obj (A.hom b c)) :
    F.map (f.hom _ _) (horizontal p s t) =
      horizontal p (F.map (f.hom _ _) s) (F.map (f.hom _ _) t) := by
  have e := congrArg R.read (f.comp (R.name s) (R.name t))
  rw [R.post,read_mul R p,read_mul R p,R.post,R.post,R.read_name,R.read_name] at e
  exact e

theorem arranged_map (t : Triple F A) :
    R.arranged (t.map f) = (D.tests.send f).panel (R.arranged t) := by
  apply Interval.Enriched.Panel.ext
  · intro i h
    change i ≤ 3 at h
    have w : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases w with rfl|rfl|rfl|rfl <;> rfl
  intro j
  change Fin 3 at j
  have r : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases r with rfl|rfl|rfl <;> exact congrArg (D.tests.col B) (R.natural_name _ _)

theorem factors_map (u : (next V).Hom ((D.tests.step D.dense).shape (rep x 3)) A) :
    R.factors ((next V).mul u f) = (R.factors u).map f := by
  have e := (D.tests.step D.dense).read_post u f
  refine (congrArg R.triple e).trans ?_
  refine Eq.trans ?_ (R.triple_arranged ((R.factors u).map f))
  apply congrArg R.triple
  exact ((arranged_map f R _).trans
    (congrArg (D.tests.send f).panel (R.arranged_triple _))).symm

end
end WeakUnits.StrictTower.Globes
