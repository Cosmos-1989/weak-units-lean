module
public import WeakUnits.PathSpanFill

@[expose] public section

/-! # The joined diagram is fibrant and satisfies every defining test of the models -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
variable (f g)

theorem extend {i : Transform D T} (a : Extends i X) (b : Extends i Y)
    (c : TrivialFibration (i.into Z)) : Extends i (obj f g) := by
  intro u
  obtain ⟨x,p⟩ := a (u.thenMap (left f g))
  obtain ⟨y,q⟩ := b (u.thenMap (right f g))
  obtain ⟨v,e,l,r⟩ := extend_path c (u.thenMap (line f g)) (x.thenMap f) (y.thenMap g)
    ((congrArg (fun s => Transform.thenMap s f) p).trans (cone_start u))
    ((congrArg (fun s => Transform.thenMap s g) q).trans (cone_finish u))
  exact ⟨cone x y v l r,ext p q e⟩

theorem fibrant (a : InjectiveFibrant X) (b : InjectiveFibrant Y) (c : InjectiveFibrant Z) :
    InjectiveFibrant (obj f g) := by
  apply (Pasting.injective_iff _).mp
  intro A B i m w
  have h := (ObjectKan.characterization i).mpr w Z c
  exact extend f g ((Pasting.injective_iff _).mpr a i m w) ((Pasting.injective_iff _).mpr b i m w)
    ((KanFibration.trivial_iff (Entire.kan m c)).mpr h)

theorem models {M : Pre C → Prop} (P : Theory M) (a : M X) (b : M Y) (c : M Z) :
    M (obj f g) :=
  P.criterion (fibrant f g (P.fibrant a) (P.fibrant b) (P.fibrant c)) fun j =>
    extend f g (Theory.extends_of_trivial (P.valid a j)) (Theory.extends_of_trivial (P.valid b j))
      (P.valid c j)

end
end WeakUnits.Theta.Positive.CommonSpan
