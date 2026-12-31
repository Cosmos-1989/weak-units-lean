module
public import WeakUnits.AxisFibre

@[expose] public section

/-! # Segal core tests on the strict fibre over every prescribed boundary -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
variable {C : Cat} {W : Wide C} {S : Support C} {X : Pre C}
    {A : Boundary (restrict W X) Z}
theorem fixed_good (d : A.Good S) (z : Z.obj 0) :
    Good (Boundary.closed W (fixed d z)) S := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro x B k K U V i j p q _ _ _ e
  let u : PartialMap V Z :=
    ⟨fun _ _ => Z.constant z _,fun w _ _ => (Z.constant_natural _ w).symm⟩
  obtain ⟨s,l,r,y⟩ := d.fill B k i j (p.post ((forget d z).val x))
    (q.post ((forget d z).power V)) u
    (PartialMap.ext fun t w => (p.val t w).property)
    (fun f a => PartialMap.ext fun t w => ((q.val f a).val t w).property)
    (Label.ext fun f a => PartialMap.ext fun t w =>
      congrArg Subtype.val (Pasting.val_eq (Label.at_eq e f a) t w))
  let v : PartialMap V ((fixed d z).obj x) :=
    ⟨fun t w => ⟨s.val t w,Pasting.val_eq r t w⟩,
      fun a t w => Subtype.ext (s.natural a t w)⟩
  exact ⟨v,PartialMap.ext fun t w => Subtype.ext (Pasting.val_eq l t w),
    PartialMap.ext fun _ _ => rfl,Label.ext fun f a => PartialMap.ext fun t w =>
      Subtype.ext (Pasting.val_eq (Label.at_eq y f a) t w)⟩

theorem fixed_segal (d : A.Good S) (k : A.LiftsOver) (z : Z.obj 0) :
    SegalFibrant S (fixed d z) :=
  ⟨fixed_injective d k z, fun _ => (exact_mapping _).mp (Action.of_closed (fixed_good d z) _)⟩

end
end WeakUnits.Theta.Positive.Outer.Axes
