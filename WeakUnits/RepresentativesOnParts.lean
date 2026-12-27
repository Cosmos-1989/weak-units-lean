module
public import WeakUnits.ChangeOnGlobes

@[expose] public section

/-! # Restricting simultaneous changes to arbitrary subpresheaves -/

namespace WeakUnits.Theta.Site.Globes
open Pasting.Arc (atEnd Rel Realizes)
noncomputable section
variable {C : Cat} {P : SetPre C} {A B E F : Part P} {z : C.Obj} {U : Part (yo z)}
  {I : Type} {Y : Pre C} {D : Globes A B U I} {i : Below B F}
  {e : Fin 2 → (space F Y).obj 0}

/-- Relative equivalence at a single letter produces a vertex of
the path space with the *entire* prescribed boundary held fixed. -/
theorem atSlot_point (k : InjectiveFibrant Y) (j : I)
    (h : Rel (evaluate Y U) (cellEnds D (restricted i e) j 0)
      (cellEnds D (restricted i e) j 1)) :
    Nonempty ((atSlot D i e j).obj 0) := by
  obtain ⟨u,l,r,s⟩ := h.compress (evaluate_fib k U)
  refine ⟨PathRestriction.point u ?_ ?_⟩
  · intro t
    have b : t = 0 ∨ t = 1 := by omega
    rcases b with rfl|rfl
    · exact l
    exact r
  exact (s.atEnd 0).trans (congrArg (fun y => (space U Y).constant y 1)
    ((congrArg (evaluate Y U).app l).trans (square D (restricted i e 0) j)))

theorem Representatives.related_of_slots (R : Representatives D i e) (k : InjectiveFibrant Y)
    (h : ∀ j, Rel (evaluate Y U) (cellEnds D (restricted i e) j 0)
      (cellEnds D (restricted i e) j 1)) :
    Rel (select Y D.old) (restricted i e 0) (restricted i e 1) := by
  apply R.related
  intro j
  obtain ⟨v⟩ := atSlot_point k j (h j)
  exact ⟨(R.covers j v).choose⟩

/-- Restrict the vertical paths witnessing a change of labels.
The intermediate subpresheaf can be completely arbitrary. -/
theorem Representatives.realizes_on (R : Representatives D i e) (k : InjectiveFibrant Y)
    (a : Below B E) (b : Below E F) :
    Realizes (select Y a) (select Y D.old)
      ((select Y b).app (e 0)) ((select Y b).app (e 1)) := by
  intro w l r s
  obtain ⟨t,u,v,m⟩ := R.realizes k w l r s
  exact ⟨(select Y b).app t,congrArg (select Y b).app u,congrArg (select Y b).app v,m⟩

end
end WeakUnits.Theta.Site.Globes
