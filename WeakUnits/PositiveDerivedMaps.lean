module
public import WeakUnits.PositiveAmbientCategory
public import WeakUnits.KanMonos
public import WeakUnits.LocalizedWeakCorner

@[expose] public section

/-! # Strict representatives into an injectively fibrant positive diagram -/
namespace WeakUnits.Theta.Positive.Derived
open Site
open Ordinary (Relative)
open Pasting (HEquiv KanTest)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q R : Space W}
theorem target (h : Fibrant R) : Relative.LocalTarget (all W) R := by
  intro X Y f w u
  have wr : (all W).weak f.retract := fun t =>
    KanTest.of_equiv (Pasting.MappingCylinder.project_equiv (f.val t))
  have k (t) : KanTest (f.front.val t) := KanTest.cancel_right (wr t) (w t)
  obtain ⟨v,e⟩ := h f.front f.front_mono
    (fun t => KanTest.vertical (a := f.front.val t) (k t) (f.front_mono t)) u
  refine ⟨f.back.seq v,?_⟩
  exact (Relative.descend (C := all W) f f.front f.back f.retract wr
    f.factored f.retracted v).trans (congrArg (all W).embed.map e)

/-- The source may be any diagram, including a nonfibrant restriction. -/
theorem represents (h : Fibrant R) (a : (all W).loc.Hom P R) :
    ∃ f : Mor P R, (all W).embed.map f = a :=
  Relative.LocalTarget.represents (target h) a

theorem equivalent (h : Fibrant R) :
    Nonempty (Ordinary.Iso (all W).loc P R) ↔
      ∃ f : Mor P R, ∀ t, KanTest (f.val t) :=
  Relative.LocalTarget.equivalent (saturated W) (target h)

end
end WeakUnits.Theta.Positive.Derived
