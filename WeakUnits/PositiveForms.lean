module
public import WeakUnits.PositiveCancellation

@[expose] public section

/-! # Normal forms for arrows up to postcomposition in a wide subcategory -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

/-- Skeletal form of an initial object in each component of a comma category. -/
structure Forms (W : Wide C) where
  reduced : ∀ {x y}, C.hom x y → Prop
  split : ∀ {x z} (f : C.hom x z), ∃ y, ∃ u : C.hom x y, ∃ v : C.hom y z,
    reduced u ∧ W.has v ∧ C.mul u v = f
  unique : ∀ {x y b z} {u : C.hom x y} {v : C.hom y z}
    {a : C.hom x b} {r : C.hom b z}, reduced u → W.has v → reduced a → W.has r →
    C.mul u v = C.mul a r → y = b ∧ HEq u a ∧ HEq v r

namespace Forms
variable (F : Forms W)

abbrev Key (x : C.Obj) := Σ y, C.hom x y

noncomputable def dest (f : C.hom x y) : C.Obj := (F.split f).choose
noncomputable def head (f : C.hom x y) : C.hom x (F.dest f) := (F.split f).choose_spec.choose
noncomputable def leg (f : C.hom x y) : C.hom (F.dest f) y :=
  (F.split f).choose_spec.choose_spec.choose

theorem normal (f : C.hom x y) : F.reduced (F.head f) :=
  (F.split f).choose_spec.choose_spec.choose_spec.1

theorem allowed (f : C.hom x y) : W.has (F.leg f) :=
  (F.split f).choose_spec.choose_spec.choose_spec.2.1

theorem factor (f : C.hom x y) : C.mul (F.head f) (F.leg f) = f :=
  (F.split f).choose_spec.choose_spec.choose_spec.2.2

noncomputable def code (f : C.hom x y) : Key x := ⟨F.dest f,F.head f⟩

theorem code_eq (f : C.hom x z) {a : C.hom x y} {r : C.hom y z}
    (u : F.reduced a) (v : W.has r) (h : C.mul a r = f) : F.code f = ⟨y,a⟩ := by
  obtain ⟨q,e,_⟩ := F.unique (F.normal f) (F.allowed f) u v ((F.factor f).trans h.symm)
  exact Sigma.ext q e

theorem stable (f : C.hom x y) {g : C.hom y z} (h : W.has g) :
    F.code (C.mul f g) = F.code f :=
  F.code_eq _ (F.normal f) (W.comp (F.allowed f) h)
    ((C.assoc _ _ _).symm.trans (congrArg (fun a => C.mul a g) (F.factor f)))

theorem retract {a : C.hom x y} (h : F.reduced a) :
    F.code a = ⟨y,a⟩ := F.code_eq a h (W.unit _) (C.right _)

theorem read (f : C.hom x z) {a : C.hom x y} (e : F.code f = ⟨y,a⟩) :
    F.reduced a ∧ ∃ v : C.hom y z, W.has v ∧ C.mul a v = f := by
  obtain ⟨h,d⟩ := Sigma.mk.inj e
  subst y
  obtain rfl := eq_of_heq d
  exact ⟨F.normal f,F.leg f,F.allowed f,F.factor f⟩

theorem leg_unique {a : C.hom x y} {p q : C.hom y z} (h : F.reduced a) (u : W.has p)
    (v : W.has q) (e : C.mul a p = C.mul a q) : p = q :=
  eq_of_heq (F.unique h u h v e).2.2

end Forms
end Positive
end WeakUnits.Theta
