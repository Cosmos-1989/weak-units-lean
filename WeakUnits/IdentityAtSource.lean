module
public import WeakUnits.UnitFromPath

@[expose] public section

/-! # Transport of a weak unit witnessed before injective replacement -/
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

/-- The lower cell may move, provided both faces trace the same path. -/
theorem identity_at_source (x : (X.obj r.low).obj 0) (u : (X.obj r.high).obj 1)
    (l : atEnd u 0 = (X.act r.down).app x)
    (s : (X.act (r.faces.face false)).app u = (X.act (r.faces.face true)).app u) :
    Identity r q ((q.compare.val (large r)).app (atEnd u 1)) := by
  let t := (q.compare.val (large r)).app u
  apply identity_from r q x rfl (side r) ((projection r Y).app t)
  · exact (q.compare.natural (face r false) u).symm.trans
      ((congrArg (q.compare.val (small r)).app s).trans (q.compare.natural (face r true) u))
  exact ⟨t,(Pasting.Arc.natural _ _ _).symm.trans (congrArg (q.compare.val (large r)).app l),
    (Pasting.Arc.natural _ _ _).symm,rfl⟩

def Witness (a : (Y.obj (large r)).obj 0) :=
  ∃ (x : (X.obj r.low).obj 0) (u : (X.obj r.high).obj 1),
    atEnd u 0 = (X.act r.down).app x ∧
    (X.act (r.faces.face false)).app u = (X.act (r.faces.face true)).app u ∧
    Rel (projection r Y) ((q.compare.val (large r)).app (atEnd u 1)) a

theorem witnessed {a : (Y.obj (large r)).obj 0} (h : Witness r q a) : Identity r q a := by
  obtain ⟨x,u,l,s,t⟩ := h
  exact Identity.change r q (identity_at_source r q x u l s) t

end Fold

end
end WeakUnits.Theta.Positive.PureSite
