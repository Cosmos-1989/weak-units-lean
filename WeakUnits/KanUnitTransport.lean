module
public import WeakUnits.KanUnitIsomorphism

@[expose] public section

/-! # Transport of the mono and weak equivalence tests across a change of unit -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject KanTest)
noncomputable section
variable {n : Nat}
namespace Grid
variable {C : Cat} {W : Wide C}
variable {L M : Space W → Pre C} {η : ∀ P, Mor P (restrict W (L P))}
    {ι : ∀ P, Mor P (restrict W (M P))}
namespace Over
variable (u : Over η ι) (P : Space W) (x : C.Obj)

theorem first_map : ((u.to P).val x).thenMap ((u.from' P).val x) = Pasting.identity _ :=
  congrArg (fun f => f.val x) (u.first P)

theorem second_map : ((u.from' P).val x).thenMap ((u.to P).val x) = Pasting.identity _ :=
  congrArg (fun f => f.val x) (u.second P)

theorem forward : KanTest ((u.to P).val x) := by
  apply KanTest.of_equiv
  refine ⟨(u.from' P).val x,?_,?_⟩
  · rw [u.first_map]
    exact .refl _
  rw [u.second_map]
  exact .refl _

theorem backward : KanTest ((u.from' P).val x) := by
  apply KanTest.of_equiv
  refine ⟨(u.to P).val x,?_,?_⟩
  · rw [u.second_map]
    exact .refl _
  rw [u.first_map]
  exact .refl _

theorem inj (m : Nat) : Function.Injective (@((u.from' P).val x).app m) := by
  have l : Function.LeftInverse (@((u.to P).val x).app m) (@((u.from' P).val x).app m) :=
    fun t => congrArg (fun f => f.app t) (u.second_map P x)
  exact l.injective

theorem conjugate {P Q : Space W} (a : Mor P Q) (b : Transform (M P) (M Q))
    (e : (ι P).seq (arrow W b) = a.seq (ι Q)) :
    (η P).seq (arrow W (((u.to P).thenMap b).thenMap (u.from' Q))) = a.seq (η Q) :=
  (congrArg (fun f => (f.seq (arrow W b)).seq (arrow W (u.from' Q)))
    (u.left P)).trans ((congrArg (fun f => f.seq (arrow W (u.from' Q))) e).trans
      (congrArg (fun f => a.seq f) (u.right Q)))

end Over

end Grid
end
end WeakUnits.Theta.Positive.PureSite.Direct
