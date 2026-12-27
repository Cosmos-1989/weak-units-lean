module
public import WeakUnits.ConstantDiskFaces

@[expose] public section

/-! # Detecting the transported identity class from a path on two equal faces -/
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

theorem identity_from (x : (X.obj r.low).obj 0)
    {D : Part (yo (C := siteCat n) (large r))}
    (e : D = skin r) (l : ∀ i, D.has (x := small r) (face r i))
    (g : (space D Y).obj 1) (s : equalSides r l g) {a : (Y.obj (large r)).obj 0}
    (h : Joins (evaluate Y D) g ((image r q).app x) a) : Identity r q a := by
  subst D
  obtain ⟨u,t⟩ := on_diagonal r g s
  rw [t] at h
  exact ⟨x,u,diagonal_inj r ((Pasting.Arc.natural _ _ _).trans
    (h.left.symm.trans (congrArg (fun f => Map.app f x) (commutes r q)))),h⟩

end Fold

end
end WeakUnits.Theta.Positive.PureSite
