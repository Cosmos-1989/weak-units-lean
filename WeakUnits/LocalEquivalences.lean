module
public import WeakUnits.MappingDetection

@[expose] public section

/-! # Equivalence on the localization detected by the enriched universal property -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Localization
variable {G : Test n → Prop} {X Y Z D : Space.{1} n} {f : Hom X Y}

def Equivalence (G : Test n → Prop) (f : Hom X Y) : Prop :=
  ∀ {Z : Space.{1} n}, Object G Z → Invertible (restrict f Z)

theorem Equivalence.of_comparison (G : Test n → Prop) (k : Trivial (compare f)) :
    Equivalence G f :=
  fun d => invertible_restrict k d.fibrant

theorem Equivalence.of_inverse (G : Test n → Prop) (k : Invertible f) :
    Equivalence G f :=
  fun {_} _ => (k.before _).zero

theorem Equivalence.comp {g : Hom Y Z} (l : Equivalence G f) (r : Equivalence G g) :
    Equivalence G (f.comp g) := fun d => (r d).comp (l d)

theorem Equivalence.left {g : Hom Y Z} (l : Equivalence G f) (r : Equivalence G (f.comp g)) :
    Equivalence G g := fun d => (l d).cancel_right (r d)

theorem Equivalence.right {g : Hom Y Z} (l : Equivalence G g) (r : Equivalence G (f.comp g)) :
    Equivalence G f := fun d => (l d).cancel_left (r d)

theorem Equivalence.invertible (l : Equivalence G f) (x : Object G X) (y : Object G Y) :
    Invertible f := detect (l x) (l y)

theorem unit_equivalence (G : Test n → Prop) (X : Space.{1} n) : Equivalence G (unit G X) :=
  fun d => (universal X d).invertible

theorem Equivalence.reflector (l : Equivalence G f) : Invertible (map G f) :=
  Equivalence.invertible
    (Equivalence.left (unit_equivalence G X) (l.comp (unit_equivalence G Y)))
    (isObject G X) (isObject G Y)

theorem criterion (G : Test n → Prop) (f : Hom X Y) :
    Equivalence G f ↔ Invertible (map G f) :=
  ⟨Equivalence.reflector,fun k => Equivalence.right (unit_equivalence G Y)
    (Equivalence.comp (unit_equivalence G X) (Equivalence.of_inverse G k))⟩

/-- The particular representative of the induced map is immaterial. -/
theorem induced (d : Equivalence G f) {i : Hom X Z} {j : Hom Y D} {p : Hom Z D}
    (u : Equivalence G i) (v : Equivalence G j) (a : Object G Z) (b : Object G D)
    (h : Homotopic (i.comp p) (f.comp j)) : Invertible p := by
  have e : Equivalence G (i.comp p) := fun k =>
    (d.comp v k).replace (h.symm.before _).zero
  exact Equivalence.invertible (u.left e) a b

end Localization

end
end WeakUnits.Rezk.Kan
