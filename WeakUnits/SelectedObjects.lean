module
public import WeakUnits.VerticalResolution
public import WeakUnits.OrdinaryFourComparison

@[expose] public section

/-! # Factoring a small collection of objects through a small full category -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

open Ordinary (RelFun Relative)
open Theta.Indexed (WeakChange)
open Theta.Indexed.SmallTests (full inclusion)
variable {C D : Relative.{1,0}} {I : Type}
namespace Selected

def on (x : I → C.Obj) (a : C.Obj) := ∃ i, x i = a

def rel (x : I → C.Obj) : Relative.{0,0} where
  toCategory := full x
  weak f := C.weak f

def expand (x : I → C.Obj) : RelFun (rel x) C := ⟨inclusion x,fun _ h => h⟩

def cast {a b c d : C.Obj} (e : a = b) (h : c = d) (f : C.Hom b d) : C.Hom a c :=
  e.symm ▸ h.symm ▸ f

theorem cast_one {a b : C.Obj} (e : a = b) : cast e e (C.one _) = C.one _ := by
  cases e; rfl

theorem cast_mul {a b c d r s : C.Obj} (e : a = b) (h : c = d) (j : r = s)
    (f : C.Hom b d) (g : C.Hom d s) :
    cast e j (C.mul f g) = C.mul (cast e h f) (cast h j g) := by
  cases e; cases h; cases j; rfl

theorem cast_weak {a b c d : C.Obj} (e : a = b) (h : c = d) (f : C.Hom b d) :
    C.weak f → C.weak (cast e h f) := by
  cases e; cases h; exact id

theorem cast_heq {a b c d : C.Obj} (e : a = b) (h : c = d) (f : C.Hom b d) :
    HEq (cast e h f) f := by
  cases e; cases h; rfl

variable (x : I → C.Obj)

def shrink : RelFun (Coreflection.full C (on x)) (rel x) where
  obj a := a.property.choose
  map {a b} f := cast a.property.choose_spec b.property.choose_spec f
  one a := cast_one (C := C) a.property.choose_spec
  mul {a b c} f g := cast_mul a.property.choose_spec b.property.choose_spec c.property.choose_spec f g
  weak {a b} f := cast_weak a.property.choose_spec b.property.choose_spec f

theorem eq {C D : Relative} (F G : RelFun C D)
    (h : F.obj = G.obj) (e : ∀ {a b} (f : C.Hom a b), HEq (F.map f) (G.map f)) :
    F = G := by
  obtain ⟨⟨i,u,_,_⟩,_⟩ := F
  obtain ⟨⟨j,v,_,_⟩,_⟩ := G
  change i = j at h
  subst j
  have z : @u = @v := funext fun _ => funext fun _ => funext fun f => eq_of_heq (e f)
  cases z
  rfl

theorem shrink_expand : (shrink x).follow (expand x) = Coreflection.incl C (on x) :=
  eq _ _ (funext fun a => a.property.choose_spec)
    (fun {a b} f => cast_heq (C := C) a.property.choose_spec b.property.choose_spec f)

end Selected

end
end WeakUnits.Rezk.Kan
