module
public import WeakUnits.PathDegrees

@[expose] public section

/-! # Prescribed paths pulled back along a substitution of old and new parts -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

variable {Q : SetPre C} {E : Part Q}
open Pasting.Arc (atEnd)
namespace PairMap
variable (f : PairMap B E)
    (e : Fin 2 → (space (full Q) T).obj 0) (g : (space E T).obj 1)
    (h : ∀ j, (select T (top E)).app (e j) = atEnd g j)

abbrev endpoints (j : Fin 2) := (f.all.back T).app (e j)
abbrev oldPath := (f.back T).app g

include h in
theorem match_ends (j) : (select T (top B)).app (f.endpoints e j) = atEnd (f.oldPath g) j :=
  (congrArg (f.back T).app (h j)).trans (Pasting.Arc.natural (f.back T) g j)

theorem pull_paths :
    (f.pull (Interval.problem e g h)).solutions =
      Indexed.Extensions (select T (top B)) (f.endpoints e) (f.oldPath g) := by
  unfold Problem.solutions pull Interval.problem
  simp only [Indexed.endpoints,Indexed.image]

end PairMap

end WeakUnits.Theta.Attachment
