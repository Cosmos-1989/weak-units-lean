module
public import WeakUnits.PuncturedJoin

@[expose] public section

/-! # The actual comparison on a bundle of slot partitions factors through the direct join test -/
namespace WeakUnits.Join
open CutMaps Nerves
open Pasting (HEquiv KanTest)
variable {A B I : Thin}

/-- Both the base and the exceptional fibre are fixed. The equality
specifies the comparison on the nose, before passage to nerves. -/
def Direct (f : Map I (sum A B)) : Prop :=
  FiniteOrder B ∧ ∃ D : Diagram A B, ∃ e : OrderIso I D.total,
    f = thenMap e.forward D.forget

theorem Direct.test {f : Map I (sum A B)} (h : Direct f) : KanTest (map f) := by
  obtain ⟨b,D,e,rfl⟩ := h
  exact KanTest.comp (KanTest.of_equiv (iso_equiv e)) (D.total_test b)

theorem Direct.equivalence {f : Map I (sum A B)} (h : Direct f) : HEquiv (induced f) :=
  (Pasting.Shape.criterion _).mpr h.test

namespace Slots.Origin
open Cutting
variable {E : Type} {S : Slots E B} (o : S.Origin) (R : E → E → Prop)
    (ev : Listed E) (b : FiniteOrder B) (j : ∀ x, Listed (S.J x))

theorem direct (e : OrderIso I (Family.bundle S R).rest) :
    Direct (o.collapse R ev b j e) := by
  let F := OrderIso.refl B.rest
  let D := (S.along F).diagram R
  let p := e.trans (o.iso R F ev b j).symm
  refine ⟨Thin.rest_finite b,D,p.trans D.totalIso.symm,?_⟩
  rw [D.via_total]
  exact map_eq fun x => congrArg D.collapse.app (D.totalIso.right (p.to x)).symm

end Slots.Origin

end WeakUnits.Join
