module
public import Std

@[expose] public section

/-!
# Eilenberg–Zilber decomposition by collapse

Sections of presheaves on a category of shapes are pulled back along
split epimorphisms from nondegenerate sections. The collapse is unique,
and can be read off through any presentation preserving nondegeneracy.
-/
namespace WeakUnits.Theta

/-- A small category of shapes with a chosen terminal point. -/
structure Cat where
  Obj : Type
  hom : Obj → Obj → Type
  unit : ∀ x, hom x x
  mul : ∀ {x y z}, hom x y → hom y z → hom x z
  left : ∀ {x y} (f : hom x y), mul (unit x) f = f
  right : ∀ {x y} (f : hom x y), mul f (unit y) = f
  assoc : ∀ {x y z t} (f : hom x y) (g : hom y z) (h : hom z t),
    mul (mul f g) h = mul f (mul g h)
  pt : Obj
  last : ∀ x, hom x pt
  unique : ∀ {x} (f : hom x pt), f = last x

/-- The properties of active and inert maps used to attach proper parts.
The size counts the slots at all levels. Globes include the point. -/
structure Support (C : Cat) where
  active : ∀ {x y}, C.hom x y → Prop
  inert : ∀ {x y}, C.hom x y → Prop
  globe : C.Obj → Prop
  size : C.Obj → Nat
  active_id : ∀ x, active (C.unit x)
  inert_id : ∀ x, inert (C.unit x)
  active_mul : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    active a → active b → active (C.mul a b)
  inert_mul : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    inert a → inert b → inert (C.mul a b)
  inert_cancel : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    inert b → inert (C.mul a b) → inert a
  mono : ∀ {x y z} {b : C.hom y z}, inert b → ∀ {a a' : C.hom x y},
    C.mul a b = C.mul a' b → a = a'
  factor : ∀ {x z} (f : C.hom x z), ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
    active a ∧ inert b ∧ C.mul a b = f
  lift : ∀ {x y z t} {a : C.hom x y} {b : C.hom z t}, active a → inert b →
    ∀ {f : C.hom x z} {g : C.hom y t}, C.mul f b = C.mul a g →
      ∃ d, C.mul a d = f ∧ C.mul d b = g
  subglobe : ∀ {x y} {b : C.hom x y}, inert b → globe y → globe x
  le : ∀ {x y} {b : C.hom x y}, inert b → size x ≤ size y
  rigid : ∀ {x y} {b : C.hom x y}, inert b → size x = size y → x = y ∧ HEq b (C.unit x)

end WeakUnits.Theta

namespace WeakUnits.Theta.Site

/-- A contravariant diagram of sets. -/
structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t

variable {C : Cat} {X Y K L : SetPre C}

/-- Yoneda presheaf at a shape. -/
def yo {C : Cat} (x : C.Obj) : SetPre C where
  obj y := C.hom y x
  res := C.mul
  ident := C.left
  comp f g t := (C.assoc f g t).symm

end WeakUnits.Theta.Site

namespace WeakUnits.Theta
open Site

/-- A split epimorphism, given by the existence of a section. -/
def Split {C : Cat} {x y} (p : C.hom x y) : Prop :=
  ∃ s, C.mul s p = C.unit y

/-- Shapes have arrows between them, nontrivial collapses decrease size, and sections determine split maps. -/
structure Collapse (C : Cat) (S : Support C) : Prop where
  connected : ∀ x y, Nonempty (C.hom x y)
  lower : ∀ {x y} {f : C.hom x y}, Split f → S.size y ≤ S.size x
  rigid : ∀ {x y} {f : C.hom x y}, Split f → S.size y = S.size x → x = y ∧ HEq f (C.unit x)
  drop : ∀ {x} (f : C.hom x x), f ≠ C.unit x →
    ∃ (y : C.Obj) (p : C.hom x y) (q : C.hom y x), Split p ∧ S.size y < S.size x ∧ C.mul p q = f
  sections : ∀ {x y} {f g : C.hom x y}, Split f → Split g →
    (∀ s, C.mul s f = C.unit y ↔ C.mul s g = C.unit y) → f = g

namespace Collapse
variable {C : Cat} {S : Support C} (H : Collapse C S) {x y z : C.Obj} {X : SetPre C}

/-- A section is nondegenerate if it is not pulled back by a proper collapse. -/
def Nondegenerate (S : Support C) (X : SetPre C) {x : C.Obj} (a : X.obj x) : Prop :=
  ∀ {y} (p : C.hom x y), Split p → ∀ b, X.res p b = a → S.size x ≤ S.size y

/-- Every section is obtained by a split collapse from a nondegenerate section. -/
theorem decompose (a : X.obj x) :
    ∃ (y : C.Obj) (p : C.hom x y) (b : X.obj y), Split p ∧ Nondegenerate S X b ∧ X.res p b = a := by sorry

include H in
/-- The reduced shape, collapse and nondegenerate section are unique. -/
theorem unique {p : C.hom x y} {q : C.hom x z} {a : X.obj y} {b : X.obj z}
    (hp : Split p) (hq : Split q) (ha : Nondegenerate S X a) (hb : Nondegenerate S X b)
    (e : X.res p a = X.res q b) : y = z ∧ HEq p q ∧ HEq a b := by sorry

end Collapse
end WeakUnits.Theta

namespace WeakUnits.Theta
open Site
open Collapse (Nondegenerate)
variable {C : Cat} {S : Support C} {X : SetPre C}

/-- A labelling preserving nondegeneracy of all sections has exactly
the same collapse as the underlying map to its source. -/
def Preserves (S : Support C) {z} (a : X.obj z) : Prop :=
  ∀ {x} (f : C.hom x z), Nondegenerate S (yo z) f → Nondegenerate S X (X.res f a)

/-- A presentation through a dimension-preserving section factors through the same collapse. -/
theorem same_collapse (H : Collapse C S) {x y z} {a : X.obj z}
    (P : Preserves (X := X) S a) {p : C.hom x y} {b : X.obj y}
    (hp : Split p) (hb : Nondegenerate S X b) (f : C.hom x z)
    (e : X.res f a = X.res p b) :
    ∃ d : C.hom y z, C.mul p d = f ∧ X.res d a = b := by sorry

end WeakUnits.Theta
