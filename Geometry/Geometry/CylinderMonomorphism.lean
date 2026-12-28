module
public import Geometry.DoubleMappingCylinder

@[expose] public section

/-! # The end at zero survives gluing along the other end -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Cylinder
variable {F G H : Full C} (f : F ⟶ G)

theorem injects_at (F : Full C) (i : Fin 2) (x : (Shape C)ᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((endpoint F i).app x).app m) :=
  fun _ _ e => congrArg Prod.fst e

theorem end_monic (F : Full C) (i : Fin 2) : CategoryTheory.Mono (endpoint F i) :=
  (NatTrans.mono_iff_mono_app _).mpr fun x => (NatTrans.mono_iff_mono_app _).mpr fun m =>
    (mono_iff_injective _).mpr (injects_at F i x m)

theorem disjoint (F : Full C) (x : (Shape C)ᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (u v : (F.obj x).obj m) :
    ((endpoint F 0).app x).app m u ≠ ((endpoint F 1).app x).app m v := by
  intro e
  have : (0 : ℕ) = 1 := congrArg (fun a : ((interval F).obj x).obj m =>
    (Small.decode (n := 1) (k := m.unop.len) a.2).last) e
  contradiction

abbrev obj := pushout (endpoint F 1) f
abbrev cap : G ⟶ obj f := pushout.inr _ _
abbrev side : interval F ⟶ obj f := pushout.inl _ _
abbrev base : F ⟶ obj f := endpoint F 0 ≫ side f

theorem square : IsPushout (endpoint F 1) f (side f) (cap f) :=
  IsPushout.of_hasPushout _ _

theorem separated {S U V W : Type} {a : S ⟶ U} {b : S ⟶ V} {c : U ⟶ W} {d : V ⟶ W}
    (p : IsPushout a b c d) {e : S ⟶ U}
    (inj : Function.Injective e) (dis : ∀ s t, e s ≠ a t) :
    Function.Injective (e ≫ c) := by
  classical
  let k : U ⟶ Option S := ↾(Function.extend e some (fun _ => none))
  let l : V ⟶ Option S := ↾fun _ => none
  have r : a ≫ k = b ≫ l := by
    apply ConcreteCategory.hom_ext
    intro x
    change Function.extend e some (fun _ => none) (a x) = none
    simp only [Function.extend,not_exists.mpr (fun y => dis y x),dite_false]
  let t := p.desc k l r
  have s (x : S) : t ((e ≫ c) x) = some x := by
    change (c ≫ t) (e x) = _
    unfold t
    rw [p.inl_desc]
    exact inj.extend_apply some (fun _ => none) x
  intro x y h
  exact Option.some.inj ((s x).symm.trans ((congrArg t h).trans (s y)))

theorem mono : CategoryTheory.Mono (base f) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro x
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro m
  exact (mono_iff_injective _).mpr
    (separated (((square f).app x).app m) (injects_at F 0 x m) (disjoint F x m))

end Cylinder
end Cylinders
end
end WeakUnits.Geometry.Sites
