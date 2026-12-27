module
public import WeakUnits.LowerEdgeBoundary

@[expose] public section

/-! # Paths between two-cells from equivalence three-cells, relative to the entire boundary -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
namespace Top
open Collapse.Wreath
open Pasting (Over KanFibration)

variable {X : Pre (theta 3)} {Y : Pre (siteCat 3)} (q : Presents X Y)

abbrev Cells := (invertible three q).toSimp
abbrev leftFace := first three (lowerEdge Y) q
abbrev rightFace := last three (lowerEdge Y) q (same Y)
abbrev Motion := Over.Path (leftFace q) (rightFace q)
abbrev boundaryPair := both three (lowerEdge Y) q (same Y)

include q in
theorem lower_kan : KanFibration (lowerEdge Y) :=
  evaluate_fib (Lower.injective q.fibrant) _

theorem cell_kan : KanFibration (boundaryPair q) :=
  both_kan three _ q (same Y)

variable {q}
variable (M : Motion q) (k : InjectiveFibrant X) (c : Complete three X)
    (e : Fin 2 → (Y.obj (small three)).obj 0) (l : (lowerEdge Y).app (e 0) = (lowerEdge Y).app (e 1))

include k c in
theorem path_equiv : HEquiv (M.evaluate e l) :=
  M.evaluate_equiv e l (lower_kan q) (cell_kan q) (end_equivalence three q k c true)

include M k c l in
theorem covered {D : Type} (d : D → (Cells q).obj 0)
    (h : ∀ x : (Cells q).obj 0, (Y.act (face three false)).app x.val = e 0 →
      (Y.act (face three true)).app x.val = e 1 →
      ∃ i, Pasting.Arc.Rel (projection three Y) (d i).val x.val) :
    Indexed.Hits (lowerEdge Y) e
      ((space ((bound 2).sk (peak 2)) (Lower.restrict Y)).constant ((lowerEdge Y).app (e 0)) 1)
      (fun i => M.edge (d i)) := by
  refine M.hits e l (lower_kan q) (cell_kan q) (end_equivalence three q k c true) d ?_
  intro x u v
  obtain ⟨i,a⟩ := h x u v
  exact ⟨i,both_rel three _ q (same Y) a⟩

end Top

end Fold

end
end WeakUnits.Theta.Positive.PureSite
