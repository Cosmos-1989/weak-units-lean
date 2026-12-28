module
public import WeakUnits.ChainLinks

@[expose] public section

/-! # A chain is uniquely determined by its labels and consecutive arrows -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative)
open Tamsamani Transfer
open Classical
noncomputable section
variable {A : Relative.{1,0}} {I : Type} {U : I → A.Obj} {m k l : Nat}

namespace Labelled
abbrev edge (x : Labelled A U m) (j : Fin m) :=
  x.arrow (show j.castSucc ≤ j.succ from Nat.le_succ j.val)

def join (p : Fin (m+1) → I) (e : Route.Links A (U ∘ p)) : Labelled A U m where
  point := p
  arrow := fun {i j} h => Route.along e i j h
  unit := Route.empty e
  law := Route.law e

theorem edge_join (p : Fin (m+1) → I) (e : Route.Links A (U ∘ p)) (i : Fin m) :
    (join (A := A) (U := U) p e).edge i = e i :=
  Route.adjacent e i

theorem rebuild (x : Labelled A U m) : join (A := A) (U := U) x.point x.edge = x := by
  refine ext rfl ?_
  intro i j h
  apply heq_of_eq
  change Route.along (A := A) (p := U ∘ x.point) x.edge i j h = x.arrow h
  induction j using Fin.induction with
  | zero =>
    have q : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst i
    rw [Route.empty,x.unit]
    rfl
  | succ j ih =>
    by_cases q : i = j.succ
    · subst i
      rw [Route.empty,x.unit]
      rfl
    have d : i ≤ j.castSucc := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h (fun t => q (Fin.ext t)))
    rw [Route.extend _ d,ih d]
    exact x.law _ _

theorem by_edges {x y : Labelled A U m} (p : x.point = y.point)
    (q : ∀ i, HEq (x.edge i) (y.edge i)) : x = y := by
  have r := x.rebuild
  have s := y.rebuild
  cases x
  cases y
  dsimp only at p
  subst_vars
  rw [← r,← s]
  exact congrArg (join (A := A) (U := U) _) (funext fun i => eq_of_heq (q i))

end Labelled

end
end WeakUnits.Rezk.Kan.MG
