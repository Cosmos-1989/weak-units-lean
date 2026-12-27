module
public import WeakUnits.FoldedBoundary
public import WeakUnits.TransportSection
public import WeakUnits.TransportGraph

@[expose] public section

/-! # Transport of the identity assignment through a common injective replacement -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
variable (r : Disks.Pair n)
variable {X : Pre (theta n)} {Y : Pre (siteCat n)} {m : Nat}

open Pasting.Arc (Rel atEnd Joins)
variable (q : Presents X Y)

abbrev projection (Y : Pre (siteCat n)) := evaluate Y (skin r)

structure Lift where
  insert : Map (Y.obj (small r)) (Y.obj (large r))
  over : insert.thenMap (projection r Y) = diagonal r Y
  correct : ∀ x, Rel (projection r Y) (insert.app ((q.compare.val (small r)).app x))
    ((image r q).app x)

theorem lift_exists (k : InjectiveFibrant X) : Nonempty (Lift r q) := by
  obtain ⟨t,h,v⟩ := Pasting.Arc.transport_section (object_kan k r.low)
    (object_kan q.fibrant (small r)) (q.equivalence ⟨r.low,pure_globe n _ r.isLow⟩)
    (evaluate_fib q.fibrant (skin r)) (image r q) (diagonal r Y) (commutes r q)
  exact ⟨⟨t,h,v⟩⟩

/-- A unit is connected to an actual degeneracy by a path whose two
    boundary faces trace the same lower path. -/
def Identity (a : (Y.obj (large r)).obj 0) :=
  ∃ (x : (X.obj r.low).obj 0) (u : (Y.obj (small r)).obj 1),
    atEnd u 0 = (q.compare.val (small r)).app x ∧
    Joins (projection r Y) ((diagonal r Y).app u) ((image r q).app x) a

namespace Lift
variable {r q} (L : Lift r q)

theorem inserted (u : (Y.obj (small r)).obj 1) :
    Joins (projection r Y) ((diagonal r Y).app u)
      (L.insert.app (atEnd u 0)) (L.insert.app (atEnd u 1)) :=
  ⟨_,(Pasting.Arc.natural L.insert u 0).symm,(Pasting.Arc.natural L.insert u 1).symm,
    congrArg (fun f => Map.app f u) L.over⟩

theorem related {a : (Y.obj (large r)).obj 0} (h : Identity r q a)
    {v : (Y.obj (small r)).obj 0} (e : (projection r Y).app a = (diagonal r Y).app v) :
    Rel (projection r Y) (L.insert.app v) a := by
  obtain ⟨x,u,i,j⟩ := h
  have l : atEnd u 1 = v := diagonal_inj r
    ((Pasting.Arc.natural _ _ _).trans (j.right.symm.trans e))
  rw [← l,← Pasting.Arc.Joins.transport (evaluate_fib q.fibrant _) (L.inserted u) j,i]
  exact L.correct x

end Lift

end Fold

end
end WeakUnits.Theta.Positive.PureSite
