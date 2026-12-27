module
public import WeakUnits.PositiveFibrant
public import WeakUnits.DiagramCylinder
public import WeakUnits.KanMonos

@[expose] public section

/-! # Positive left Kan extension preserves all objectwise weak equivalences -/
namespace WeakUnits.Theta.Positive.Forms
open Pasting (Map KanTest HEquiv)
variable {C : Cat} {W : Wide C} (R : Forms W) {P Q : Space W}

theorem weak_on_monos (a : Mor P Q) (i : a.Monic) (w : ∀ x, KanTest (a.val x)) (x) :
    KanTest ((R.map a).val x) :=
  KanTest.of_extension (R.mono a i x) (R.vertical_test a (fun y => KanTest.vertical (w y) (i y)) x)

theorem identity_value (x) :
    (R.map P.id).val x = Pasting.identity ((R.lan P).obj x) := by
  apply Pasting.Map.ext
  rintro n ⟨y,f,u,t⟩
  exact R.on_sum P.id u t

/-- The two end inclusions into the diagram mapping cylinder are
monic. This gives the assertion for arbitrary weak maps without
assuming objectwise Kan conditions on either diagram. -/
theorem preserves_weak (a : Mor P Q) (w : ∀ x, KanTest (a.val x)) (x) :
    KanTest ((R.map a).val x) := by
  have h : ∀ y, KanTest (a.front.val y) := fun y =>
    KanTest.cancel_right (KanTest.of_equiv (Pasting.MappingCylinder.project_equiv (a.val y))) (w y)
  have p : KanTest ((R.map a.front).val x) := R.weak_on_monos a.front a.front_mono h x
  have q : KanTest ((R.map a.back).val x) :=
    R.weak_on_monos a.back a.back_mono (fun y => KanTest.of_equiv (a.back_weak y)) x
  have r : KanTest ((R.map a.retract).val x) := by
    apply KanTest.cancel_left q
    change KanTest (((R.map a.back).thenMap (R.map a.retract)).val x)
    rw [← map_comp,a.retracted,identity_value]
    exact KanTest.of_equiv ⟨Pasting.identity _,.refl _,.refl _⟩
  rw [← a.factored,R.map_comp]
  exact fun {_} k => KanTest.comp p r k

include R in
theorem bar_weak (a : Mor P Q) (w : ∀ x, KanTest (a.val x)) (x) :
    KanTest ((barMap a).val x) := by
  have proj (A : Space W) : KanTest ((R.project A).val x) := by
    change KanTest (R.compare A x)
    let c := R.retractBar A x
    intro K h
    exact KanTest.of_equiv (f := R.compare A x) ⟨c.sectionMap,.step ⟨c.run,c.natural,c.start,c.finish⟩,
      by rw [show c.sectionMap.thenMap (R.compare A x) = Pasting.identity _ from
        Pasting.Map.ext c.right]; exact .refl _⟩ h
  apply KanTest.cancel_right (proj Q)
  change KanTest (((barMap a).thenMap (R.project Q)).val x)
  rw [R.project_natural]
  exact KanTest.comp (proj P) (R.preserves_weak a w x)

end WeakUnits.Theta.Positive.Forms
