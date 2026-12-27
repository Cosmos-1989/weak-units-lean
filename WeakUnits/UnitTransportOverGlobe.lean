module
public import WeakUnits.TransportIdentities
public import WeakUnits.ProductComponents

@[expose] public section

/-! # Compatibility of unit classes over an arbitrary prescribed lower path -/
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

variable {a b : (Y.obj (large r)).obj 0}

theorem lift_iff (L : Lift r q) {v : (Y.obj (small r)).obj 0}
    (e : (projection r Y).app a = (diagonal r Y).app v) :
    Identity r q a ↔ Rel (projection r Y) (L.insert.app v) a := by
  refine ⟨fun h => L.related h e,fun h => ?_⟩
  obtain ⟨x,l⟩ := (q.equivalence ⟨r.low,pure_globe n _ r.isLow⟩).onto v
  obtain ⟨u,j,t⟩ := Pasting.Families.lift_eq (object_kan q.fibrant (small r)) l
  refine ⟨x,u,j,Pasting.Arc.Joins.change (evaluate_fib q.fibrant _) (L.inserted u) ?_ ?_⟩
  · rw [j]; exact L.correct x
  rw [t]; exact h

theorem joins (k : InjectiveFibrant X) (ha : Identity r q a) (hb : Identity r q b)
    (u : (Y.obj (small r)).obj 1)
    (l : (projection r Y).app a = (diagonal r Y).app (atEnd u 0))
    (t : (projection r Y).app b = (diagonal r Y).app (atEnd u 1)) :
    Joins (projection r Y) ((diagonal r Y).app u) a b := by
  obtain ⟨L⟩ := lift_exists r q k
  exact Pasting.Arc.Joins.change (evaluate_fib q.fibrant _) (L.inserted u)
    (L.related ha l) (L.related hb t)

theorem Identity.change (h : Identity r q a) (f : Rel (projection r Y) a b) :
    Identity r q b := by
  obtain ⟨x,u,l,v⟩ := h
  exact ⟨x,u,l,Pasting.Arc.Joins.change (evaluate_fib q.fibrant _) v (.refl _) f⟩

theorem identity_of_rel {x : (X.obj r.low).obj 0}
    (h : Rel (projection r Y) ((image r q).app x) a) : Identity r q a := by
  let y := (q.compare.val (small r)).app x
  let u := (Y.obj (small r)).constant y 1
  let t := (Y.obj (large r)).constant ((image r q).app x) 1
  have d : (projection r Y).app t = (diagonal r Y).app u :=
    ((projection r Y).natural _ _).trans
      ((congrArg (fun z => (space (skin r) Y).constant z 1)
        (congrArg (fun f => Map.app f x) (commutes r q))).trans ((diagonal r Y).natural _ _).symm)
  exact ⟨x,u,Pasting.Arc.constant _ _,Pasting.Arc.Joins.change (evaluate_fib q.fibrant _)
    ⟨t,Pasting.Arc.constant _ _,Pasting.Arc.constant _ _,d⟩ (.refl _) h⟩

end Fold

end
end WeakUnits.Theta.Positive.PureSite
