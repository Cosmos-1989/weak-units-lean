module
public import WeakUnits.PositiveDerivedMaps
public import WeakUnits.HomotopyClasses
public import WeakUnits.WideParameters

@[expose] public section

/-! # Mapping classes of positive presheaves detect equality of localized labels -/
namespace WeakUnits.Theta.Positive.Derived
open Site
open Ordinary (Relative)
open Pasting (HEquiv KanTest)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q R : Space W}
open Pasting.Ho (category cls invertible)
theorem mapping_test (k : Fibrant R) {f : Mor P Q}
    (w : (all W).weak f) : HEquiv (f.into R) := by
  have b : HEquiv (f.back.into R) :=
    .of_trivial (k.strong _ f.back_mono (f.back_weak.local f.back_mono))
  have r : HEquiv (f.retract.into R) := .cancel_right b
    (show HEquiv (Pasting.identity (Q.maps R)) from ⟨Pasting.identity _,.refl _,.refl _⟩)
  have l (i) : KanTest (f.front.val i) :=
    KanTest.cancel_right (KanTest.of_equiv
      (Pasting.MappingCylinder.project_equiv (f.val i))) (w i)
  exact r.comp (.of_trivial (k.strong _ f.front_mono
    (fun i => KanTest.vertical (l i) (f.front_mono i))))

def oppositeHo : Ordinary.Category.{1,0} where
  Obj := category.Obj
  Hom X Y := category.Hom Y X
  one := category.one
  mul p q := category.mul q p
  left := category.right
  right := category.left
  assoc a b c := (category.assoc c b a).symm

def mapsInto (R : Space W) : Ordinary.Fun (all W).toCategory oppositeHo where
  obj P := P.maps R
  map f := cls (f.into R)
  one _ := rfl
  mul _ _ := rfl

def inverts (h : Fibrant R) : Relative.Inverts (C := all W) (mapsInto R) where
  undo f w := ((invertible _).mpr (mapping_test h (f := f) w)).choose
  unit f w := ((invertible _).mpr (mapping_test h (f := f) w)).choose_spec.2
  counit f w := ((invertible _).mpr (mapping_test h (f := f) w)).choose_spec.1

theorem equal_classes (h : Fibrant R) {f g : Mor P R}
    (e : (all W).embed.map f = (all W).embed.map g) :
    (P.maps R).cls f.plain = (P.maps R).cls g.plain := by
  have a : cls (f.into R) = cls (g.into R) :=
    congrArg (Relative.lift (mapsInto R) (inverts h)).map e
  exact (Pasting.Ho.cls_eq.mp a).vertices R.id.plain

end
end WeakUnits.Theta.Positive.Derived
