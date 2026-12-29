module
public import WeakUnits.ThreeColumnEvaluation

@[expose] public section

/-! # Internal triples are exactly the panels on three columns -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

variable {A : Enriched V} {a b c d : A.Obj}

namespace Reading
variable (R : Reading D x F) (p : Pairing F) (t : Triple F A)

def arranged : (D.tests.columns A).Panel (rep x 3) where
  obj i _ := if i = 0 then t.w else if i = 1 then t.x else if i = 2 then t.y else t.z
  col i := if i.val = 0 then D.tests.col A (R.name t.first)
    else if i.val = 1 then D.tests.col A (R.name t.second) else D.tests.col A (R.name t.third)
  src := by
    intro i
    change Fin 3 at i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl <;> rfl
  dst := by
    intro i
    change Fin 3 at i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl <;> rfl

variable (u : (D.tests.columns A).Panel (rep x 3))

def triple : Triple F A :=
  let q := D.tests.path u
  ⟨q.vertex 0 (Nat.zero_le _), q.vertex 1 (show 1 ≤ 3 by decide),
    q.vertex 2 (show 2 ≤ 3 by decide), q.vertex 3 (Nat.le_refl _),
    R.read (q.edge (0 : Fin 3)),R.read (q.edge (1 : Fin 3)),R.read (q.edge (2 : Fin 3))⟩

theorem triple_arranged : R.triple (R.arranged t) = t := by
  change Triple.mk t.w t.x t.y t.z (R.read (R.name t.first)) (R.read (R.name t.second))
    (R.read (R.name t.third)) = t
  rw [R.read_name, R.read_name, R.read_name]

theorem arranged_triple : R.arranged (R.triple u) = u := by
  refine Eq.trans ?_ (D.tests.panel_path u)
  apply Interval.Enriched.Panel.ext
  · intro i hi
    change i ≤ 3 at hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  intro i
  change Fin 3 at i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl <;>
    exact congrArg (D.tests.col A) (R.name_read _)

end Reading
end
end WeakUnits.StrictTower.Globes
