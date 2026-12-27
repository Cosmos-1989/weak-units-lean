module
public import WeakUnits.NerveShape
public import WeakUnits.ConicalBundle

@[expose] public section

/-! # The canonical comparison on the punctured Grothendieck construction

The fibres over the ordinary base points collapse onto the right summand.
On the exceptional fibre the comparison restricts to the left inclusion.
There is no assumption that either factor contracts or is nonempty.
-/
namespace WeakUnits.Join
open CutMaps
open Pasting (HEquiv KanTest)
variable {A B I : Thin}

namespace Diagram
variable (D : Diagram A B)
open Nerves

theorem project_equiv : HEquiv (map D.project) :=
  ⟨map D.roof,(zig (.up D.deformation)).symm,
    .of_eq (congrArg map D.retraction)⟩

theorem collapse_test (b : FiniteOrder B) : KanTest (map D.collapse) :=
  KanTest.comp (inclusion (P := D.old (fun _ => False)) (fun k a => D.extend b k a))
    (KanTest.of_equiv D.project_equiv)

theorem collapse_equiv (b : FiniteOrder B) : HEquiv (induced D.collapse) :=
  (Pasting.Shape.criterion _).mpr (D.collapse_test b)

theorem collapse_root (x : A.Obj) :
    D.collapse.app ⟨.root x,trivial⟩ = Sum.inl x := rfl

theorem collapse_slot (y : B.Obj) (x) :
    D.collapse.app ⟨.slot y x,trivial⟩ = Sum.inr y := rfl

end Diagram

namespace Slots.Origin
open Cutting Nerves
variable {E : Type} {S : Slots E B} (o : S.Origin) (R : E → E → Prop)
    (ev : Listed E) (b : FiniteOrder B) (j : ∀ x, Listed (S.J x))

noncomputable def collapse (e : OrderIso I (Family.bundle S R).rest) :
    Map I (sum (flags (Subdivision.ideals R)) B.rest) :=
  let F := OrderIso.refl B.rest
  thenMap (thenMap e.forward (o.iso R F ev b j).backward)
    ((S.along F).diagram R).collapse

theorem collapse_test (e : OrderIso I (Family.bundle S R).rest) :
    KanTest (map (o.collapse R ev b j e)) :=
  let F := OrderIso.refl B.rest
  KanTest.comp (KanTest.of_equiv ((iso_equiv e).comp (iso_equiv (o.iso R F ev b j).symm)))
    (((S.along F).diagram R).collapse_test (Thin.rest_finite b))

theorem collapse_equiv (e : OrderIso I (Family.bundle S R).rest) :
    HEquiv (induced (o.collapse R ev b j e)) :=
  (Pasting.Shape.criterion _).mpr (o.collapse_test R ev b j e)

end Slots.Origin
end WeakUnits.Join
