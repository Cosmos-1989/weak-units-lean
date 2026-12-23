module
public import WeakUnits.ChangeOnGlobes

@[expose] public section

/-! # Choosing independent generator paths with prescribed lower path -/
namespace WeakUnits.Theta.Site
open Pasting (Simp Map Sub PartialMap Arrow KanFibration)
variable {C : Cat} {P : SetPre C} {A B : Part P} {z : C.Obj} {U : Part (yo z)} {I : Type}
  {Y : Pre C} {m n k : Nat}

namespace Globes
variable (D : Globes A B U I)
open Pasting.Arc (atEnd across border)
open Pasting.Families (pi)
variable (e : Fin 2 → (space B Y).obj 0) (g : (space A Y).obj 1)

open Pasting.Arc (Joins Rel)

def runs (j : I) := Joins (evaluate Y U) ((rim D Y j).app g)
  (cellEnds D e j 0) (cellEnds D e j 1)

/-- A generating cell can use a known edge (for example the identity on
    a varying boundary) after comparing its two ends in their fibres. -/
theorem from_edge {j : I} (k : InjectiveFibrant Y) (b : (Y.obj z).obj 1)
    (h : (evaluate Y U).app b = (rim D Y j).app g)
    (l : ∀ i, Rel (evaluate Y U) (atEnd b i) (cellEnds D e j i)) :
    runs D e g j :=
  Pasting.Arc.Joins.change (evaluate_fib k _) ⟨b,rfl,rfl,h⟩ (l 0) (l 1)

theorem choose (h : ∀ j, (select Y D.old).app (e j) = atEnd g j)
    (u : ∀ j, runs D e g j) :
    ∃ t : (space B Y).obj 1, (∀ j, atEnd t j = e j) ∧ (select Y D.old).app t = g := by
  let b := fun j => Classical.choose (u j)
  have ok (j) : atEnd (b j) 0 = cellEnds D e j 0 ∧ atEnd (b j) 1 = cellEnds D e j 1 ∧
      (evaluate Y U).app (b j) = (rim D Y j).app g :=
    Classical.choose_spec (u j)
  obtain ⟨t,c,d⟩ := join D g b (fun j => (ok j).2.2)
  refine ⟨t,fun i => ext D ?_ ?_,c⟩
  · exact (congrArg (fun z => atEnd z i) c).trans (h i).symm
  intro j
  have v := congrArg (fun z => atEnd z i) (d j)
  have r : i = 0 ∨ i = 1 := by omega
  rcases r with rfl|rfl
  · exact v.trans (ok j).1
  exact v.trans (ok j).2.1

end Globes
end WeakUnits.Theta.Site
