module
public import WeakUnits.CompleteThetaPathArrows
public import WeakUnits.PositiveArrowClasses

@[expose] public section

/-! # Components detect equality of localized arrows between complete models -/
namespace WeakUnits.Theta.Direct.Local
open Site Positive
open Ordinary (Relative)
noncomputable section
variable {n : Nat} {X Y Z : (spaces n).Obj}

open Pasting.Ho (cls invertible)

def mapsInto (Z : (spaces n).Obj) :
    Ordinary.Fun (spaces n).toCategory Derived.oppositeHo where
  obj X := X.val.maps Z.val
  map f := cls (f.into Z.val)
  one _ := rfl
  mul _ _ := rfl

theorem test (Z : (spaces n).Obj) (f : (spaces n).Hom X Y) (w : (spaces n).weak f) :
    Pasting.HEquiv (f.into Z.val) :=
  Entire.into_equiv (f := f) ((weak_iff f).mp w) (Direct.injective Z.property)

def inverts (Z : (spaces n).Obj) : Relative.Inverts (C := spaces n) (mapsInto Z) where
  undo f w := ((invertible _).mpr (test Z f w)).choose
  unit f w := ((invertible _).mpr (test Z f w)).choose_spec.2
  counit f w := ((invertible _).mpr (test Z f w)).choose_spec.1

theorem same_iff (p q : (spaces n).Hom X Y) :
    (spaces n).embed.map p = (spaces n).embed.map q ↔ Related p q := by
  refine ⟨fun h => ?_,same (X := X) (Y := Y)⟩
  have a : cls (p.into Y.val) = cls (q.into Y.val) :=
    congrArg (Relative.lift (mapsInto Y) (inverts Y)).map h
  exact (Pasting.Ho.cls_eq.mp a).vertices (Transform.id Y.val).plain

theorem target (Z : (spaces n).Obj) : Relative.LocalTarget (spaces n) Z := by
  intro X Y f w b
  obtain ⟨z,h⟩ := (test Z f w).onto b.plain
  rw [← Transform.plain_forget z] at h
  exact ⟨Transform.forget z,same (X := X) (Y := Z) h⟩

theorem representative (t : (spaces n).loc.Hom X Y) :
    ∃ p : (spaces n).Hom X Y, (spaces n).embed.map p = t :=
  Relative.LocalTarget.represents (target Y) t

end
end WeakUnits.Theta.Direct.Local
