module
public import WeakUnits.DiagonalLifting

@[expose] public section

/-! # Kan and trivial fibration criteria for bisimplicial diagonals -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

open Horn
variable {f : Transform X Y}

theorem diagonal_fills (k : Injective f) (h : ∀ m, Fills (rowMap f m)) :
    Fills (diagMap f) :=
  fun n i q l => diagonal_lift k (h n n i q l)

theorem diagonal_kan (k : InjectiveFibrant X) (h : ∀ m, KanObject (row X m)) :
    KanObject (diag X) := by
  apply (object_test _).mpr
  intro n i q l p
  obtain ⟨z,e⟩ := k _ (Variable.mono (enlarge (horn n i))) (vertical_test _) (crossFamily p).pack
  obtain ⟨w,a⟩ := (object_test _).mp (h n) n i q l (top z)
  exact ⟨descend w,(congrArg descend a).trans (agree p z e)⟩

theorem diagonal_fibration (k : Injective f) (h : ∀ m, Fills (rowMap f m))
    (b : KanObject (diag Y)) : KanFibration (diagMap f) :=
  fibration (diagonal_fills k h) b

theorem diagonal_trivial (k : Injective f) (h : ∀ m, TrivialFibration (rowMap f m)) :
    TrivialFibration (diagMap f) :=
  Skeleta.trivial_iff.mpr fun n => diagonal_lift k (h n _)

end Bisimplex
end WeakUnits.Theta
