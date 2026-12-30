module
public import WeakUnits.PathSpanModels

@[expose] public section

/-! # Both projections of a path span over two equivalences are equivalences -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
variable (f g)

theorem commute : Related ((left f g).thenMap f) ((right f g).thenMap g) := by
  rw [start,finish]
  exact Arc.same (X := (obj f g).maps Z) (Cotensor.evaluate (line f g))

theorem trivial_right (a : InjectiveFibrant X) (c : InjectiveFibrant Z)
    (e : ∀ x, HEquiv (f.val x)) (x : C.Obj) :
    TrivialFibration ((right f g).val x) :=
  Fork.first_trivial (MappingPath.end_trivial (Site.object_kan a x) (Site.object_kan c x) (e x))

theorem both (a : InjectiveFibrant X) (c : InjectiveFibrant Z)
    (e : ∀ x, HEquiv (f.val x)) (d : ∀ x, HEquiv (g.val x)) :
    (∀ x, HEquiv ((left f g).val x)) ∧ ∀ x, HEquiv ((right f g).val x) := by
  have r (x) : HEquiv ((right f g).val x) := .of_trivial (trivial_right f g a c e x)
  refine ⟨fun x => HEquiv.cancel_right (e x) ?_,r⟩
  exact HEquiv.transport ((Direct.Interval.of_related c (commute f g).symm).component x) ((r x).comp (d x))

end
end WeakUnits.Theta.Positive.CommonSpan
