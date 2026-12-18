module
public import WeakUnits.TreeFaces

@[expose] public section

/-! # The presheaf freely closed under all the chosen attaching tests -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

namespace Raw

variable {a : Input J X i} {z : C.Obj}

variable (J X)

def object (x : C.Obj) : Simp where
  obj n := {t : Raw J X x n // Good t}
  act u t := ⟨vert u t.val,t.property.vertical u⟩
  ident := by
    rintro n ⟨t,g⟩
    apply Subtype.ext
    cases g with
    | old s => exact congrArg old ((X.obj x).ident s)
    | @add _ _ i a _ _ t h =>
      exact (congrArg (plug a) (((J i).dst.obj x).ident t)).trans (outside _ t h)
  comp := by
    rintro k m n u v ⟨t,g⟩
    apply Subtype.ext
    cases g with
    | old s => exact congrArg old ((X.obj x).comp u v s)
    | @add _ _ i a _ l t _ =>
      exact (vplug l u _).trans (congrArg (plug a) (((J i).dst.obj x).comp u v t))

def action (f : C.hom x y) : Map (object X J y) (object X J x) where
  app t := ⟨horiz f t.val,t.property.horizontal f⟩
  natural := by
    rintro m n u ⟨t,g⟩
    apply Subtype.ext
    cases g with
    | old s => exact congrArg old ((X.act f).natural u s)
    | @add _ _ i a _ l t _ =>
      exact (hplug l f _).trans ((congrArg (plug a) (((J i).dst.act f).natural u t)).trans
        (vplug l u _).symm)

end Raw
open Raw

def free (J : I → Test C) (X : Pre C) : Pre C where
  obj := object X J
  act := action X J
  ident := by
    rintro x n ⟨t,g⟩
    apply Subtype.ext
    cases g with
    | old s => exact congrArg old (X.ident s)
    | @add _ _ i a _ _ t h =>
      exact (congrArg (plug a) ((J i).dst.ident t)).trans (outside _ t h)
  comp := by
    rintro x y z n f g ⟨t,w⟩
    apply Subtype.ext
    cases w with
    | old s => exact congrArg old (X.comp f g s)
    | @add _ _ i a _ l t _ =>
      exact (hplug l f _).trans (congrArg (plug a) ((J i).dst.comp f g t))

def unit (J : I → Test C) (X : Pre C) : Transform X (free J X) :=
  ⟨fun _ => ⟨fun t => ⟨.old t,.old _⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem unit_mono (J : I → Test C) (X : Pre C) : Mono (unit J X) :=
  fun _ _ _ _ e => Raw.old.inj (congrArg Subtype.val e)

end
end SmallObject
end WeakUnits.Theta
