module
public import WeakUnits.WordSaturation
public import WeakUnits.SimplicialHomotopy

@[expose] public section

/-! # Homotopy classes of maps as an ordinary test category -/

namespace WeakUnits.Pasting.Ho
open Ordinary (Relative UnitArrow)
noncomputable section
variable {X Y Z T : Simp} {f : Map X Y}

def rel (X Y : Simp) : Setoid (Map X Y) :=
  ⟨Homotopic,⟨Homotopic.refl,Homotopic.symm,Homotopic.trans⟩⟩

abbrev Arrows (X Y : Simp) := Quotient (rel X Y)
def cls (f : Map X Y) : Arrows X Y := Quotient.mk (rel X Y) f

theorem cls_eq {f g : Map X Y} : cls f = cls g ↔ Homotopic f g :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := rel X Y) h⟩

def compose : Arrows X Y → Arrows Y Z → Arrows X Z :=
  Quotient.lift₂ (fun f g => cls (f.thenMap g)) (by
    intro f g f' g' t u
    exact cls_eq.mpr ((Homotopic.post t g).trans (Homotopic.pre u f')))

def category : Ordinary.Category.{1,0} where
  Obj := Simp
  Hom := Arrows
  one X := cls (identity X)
  mul := compose
  left f := Quotient.inductionOn f fun _ => rfl
  right f := Quotient.inductionOn f fun _ => rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ => rfl

theorem invertible (f : Map X Y) : UnitArrow (A := category) (cls f) ↔ HEquiv f := by
  constructor
  · rintro ⟨g,e,u⟩
    obtain ⟨g,rfl⟩ := Quotient.exists_rep g
    exact ⟨g,cls_eq.mp e,cls_eq.mp u⟩
  · rintro ⟨g,e,u⟩
    exact ⟨cls g,cls_eq.mpr e,cls_eq.mpr u⟩

def inverts {C : Relative.{1,0}} (F : Ordinary.Fun C.toCategory category)
    (h : ∀ {a b} (f : C.Hom a b), C.weak f → UnitArrow (A := category) (F.map f)) :
    Relative.Inverts (C := C) F where
  undo f e := (h f e).choose
  unit f e := (h f e).choose_spec.1
  counit f e := (h f e).choose_spec.2

end
end WeakUnits.Pasting.Ho
