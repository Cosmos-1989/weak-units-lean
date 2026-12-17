module
public import WeakUnits.PositiveColimit

@[expose] public section

/-! # A normal form criterion for monomorphism-preserving left Kan extension -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

theorem left_kan (H : Forms W) :
    ∃ (L : Space W → Pre C) (η : ∀ P, Mor P (restrict W (L P))),
      (∀ (P : Space W) (T : Pre C) (a : Mor P (restrict W T)),
        ∃ b : Transform (L P) T, (η P).seq (arrow W b) = a ∧
          ∀ c : Transform (L P) T, (η P).seq (arrow W c) = a → c = b) ∧
      (∀ (P Q : Space W) (a : Mor P Q),
        (∀ x n, Function.Injective (@(a.val x).app n)) →
          ∀ b : Transform (L P) (L Q), (η P).seq (arrow W b) = a.seq (η Q) →
            ∀ x n, Function.Injective (@(b.val x).app n)) := by
  refine ⟨H.lan,H.eta,fun _ _ a => H.adjunction a,?_⟩
  intro P Q a h b e
  have g : b = H.map a :=
    (H.extend_back b).symm.trans (congrArg H.extend e)
  rw [g]
  exact H.mono a h

end Forms
end Positive
end WeakUnits.Theta
