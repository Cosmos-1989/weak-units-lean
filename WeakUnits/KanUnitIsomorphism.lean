module
public import WeakUnits.PositiveKanTests
public import WeakUnits.FixedNatural

@[expose] public section

/-! # Left Kan extensions with differing choices of the unit -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject KanTest)
noncomputable section
variable {n : Nat}
namespace Grid
variable {C : Cat} {W : Wide C}
variable {L M : Space W → Pre C} {η : ∀ P, Mor P (restrict W (L P))}
    {ι : ∀ P, Mor P (restrict W (M P))}
theorem LeftKan.ext (k : LeftKan W L η) {P : Space W} {T : Pre C}
    {f g : Transform (L P) T} (e : (η P).seq (arrow W f) = (η P).seq (arrow W g)) :
    f = g := by
  obtain ⟨_,_,u⟩ := k P T ((η P).seq (arrow W g))
  exact (u _ e).trans (u _ rfl).symm

/-- The inverse equations are strict, even on diagrams that are not
objectwise fibrant. -/
structure Over (η : ∀ P, Mor P (restrict W (L P))) (ι : ∀ P, Mor P (restrict W (M P))) where
  to : ∀ P, Transform (L P) (M P)
  from' : ∀ P, Transform (M P) (L P)
  left : ∀ P, (η P).seq (arrow W (to P)) = ι P
  right : ∀ P, (ι P).seq (arrow W (from' P)) = η P
  first : ∀ P, (to P).thenMap (from' P) = Transform.id _
  second : ∀ P, (from' P).thenMap (to P) = Transform.id _

theorem LeftKan.comparison (k : LeftKan W L η) (l : LeftKan W M ι) : Nonempty (Over η ι) := by
  let a := fun P => (k P _ (ι P)).choose
  let b := fun P => (l P _ (η P)).choose
  have p : ∀ P, (η P).seq (arrow W (a P)) = ι P := fun P => (k P _ (ι P)).choose_spec.1
  have q : ∀ P, (ι P).seq (arrow W (b P)) = η P := fun P => (l P _ (η P)).choose_spec.1
  refine ⟨⟨a,b,p,q,?_,?_⟩⟩
  · intro P
    exact k.ext ((congrArg (fun f => f.seq (arrow W (b P))) (p P)).trans (q P))
  intro P
  exact l.ext ((congrArg (fun f => f.seq (arrow W (a P))) (q P)).trans (p P))

end Grid
end
end WeakUnits.Theta.Positive.PureSite.Direct
