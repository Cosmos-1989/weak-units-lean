module
public import WeakUnits.LargeBox

@[expose] public section

/-! # Cylinder lifting is stable under restriction of power parameters -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}

theorem box_lift {U : Part A} {V : Part B} (e : Extends (box U V) C) :
    Lift V (pre (incl U) C) := by
  intro g h j
  have a : Compatible (uncurry h) (uncurry g) :=
    fun {p k} x y => (app_eq (app_eq j y) (x,Op.ident p,Delta.ident k)).symm
  obtain ⟨w,l,r⟩ := extend_box a e
  refine ⟨curry w,?_,?_⟩
  · refine Eq.trans ?_ (abstracted g)
    exact Hom.ext fun y => Hom.ext fun x =>
      r x.1 (V.obj.res x.2.1 x.2.2 y)
  refine Eq.trans ?_ (abstracted h)
  exact Hom.ext fun y => Hom.ext fun x =>
    l x.1 (B.res x.2.1 x.2.2 y)

def swap (A : Space.{u} n) (B : Space.{v} n) :
    Hom (cylinder (prod A B)) (prod A (cylinder B)) :=
  ⟨fun t => (t.2.1,t.1,t.2.2),fun _ _ _ => rfl⟩

def unswap (A : Space.{u} n) (B : Space.{v} n) :
    Hom (prod A (cylinder B)) (cylinder (prod A B)) :=
  ⟨fun t => (t.2.1,t.1,t.2.2),fun _ _ _ => rfl⟩

theorem Fibrant.tube {B : Space.{0} n} (k : Fibrant C) (A : Part B) (i) :
    Extends (Kan.tube A i) C := by
  intro g
  obtain ⟨h,e,_⟩ := k.lift A i g (endMap _) rfl
  exact ⟨h,e⟩

theorem Fibrant.box {A B : Space.{0} n} (k : Fibrant C) (U : Part A) (V : Part B) (i) :
    Extends (Kan.box U (Kan.tube V i)) C := by
  intro g
  let v : Hom (Kan.tube (Kan.box U V) i).obj (Kan.box U (Kan.tube V i)).obj :=
    ⟨fun x => ⟨(swap A B).app x.val,or_assoc.mp x.property⟩,fun _ _ _ => rfl⟩
  obtain ⟨h,e⟩ := k.tube (Kan.box U V) i (v.comp g)
  exact ⟨(unswap A B).comp h,Hom.ext fun x => app_eq e ⟨(unswap A B).app x.val,
    or_assoc.mpr x.property⟩⟩

theorem Fibrant.pre {A : Space.{0} n} (k : Fibrant C) (U : Part A) :
    FibreMap (Kan.pre (incl U) C) := by
  rintro _ ⟨B,V,i,rfl⟩
  exact box_lift (k.box U V i)

end
end WeakUnits.Rezk.Kan
