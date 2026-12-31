module
public import Std

@[expose] public section

/-!
# All finite Θ categories and the two faces of each globe

Coordinates specify the wreath product without a choice of how to
compute the intermediate slot. The support and collapse laws are
required at all levels, beginning with a point. The two faces
cover all nonactive maps into each positive globe and agree precisely
on the nonactive part of the previous globe.
-/
namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj

namespace Arrow

variable {m n k l : Nat}

/-- Simplicial operators are determined by their vertex maps. -/
theorem ext {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl

/-- The identity on a finite ordinal. -/
def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h

/-- The composite of two ordinal maps. -/
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)

/-- Image of the initial vertex. -/
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
/-- The image of the final vertex. -/
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)

end Arrow
end WeakUnits.Pasting

namespace WeakUnits.Theta
open WeakUnits.Pasting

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

/-- A string of suspensions labelled by objects of the inner category. -/
structure Shape (C : Cat) where
  len : Nat
  slot : Fin len → C.Obj

variable {C : Cat} {m n k : Nat}

/-- The image of the source interval i traverses the target interval j. -/
def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt

/-- A wreath morphism is an ordinal map with one inner map per crossing. -/
structure Hom (X Y : Shape C) where
  outer : Arrow X.len Y.len
  inner : ∀ i j, Cross outer i j → C.hom (X.slot i) (Y.slot j)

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

namespace Support.Ordinal
variable {m n : Nat}

/-- An ordinal map is active when it preserves both endpoints. -/
def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n

/-- An inert ordinal map includes a consecutive interval. -/
def Inert (f : Arrow m n) : Prop := ∀ i h, f.atV i h = f.first + i

end Support.Ordinal

namespace Support.Wreath
variable {C : Cat} (S : Support C) {X Y Z T : Shape C}

/-- Activity on the outer ordinal and every crossed slot. -/
def Active (f : Hom X Y) : Prop :=
  Ordinal.Active f.outer ∧ ∀ i j h, S.active (f.inner i j h)

/-- Inertness on the outer ordinal and every crossed slot. -/
def Inert (f : Hom X Y) : Prop :=
  Ordinal.Inert f.outer ∧ ∀ i j h, S.inert (f.inner i j h)

/-- A point or a suspension of a globe. -/
def Globe (X : Shape C) : Prop :=
  X.len ≤ 1 ∧ ∀ i, S.globe (X.slot i)

end Support.Wreath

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

/-- Every active map to a globe has a section. -/
def GlobeSplit {C : Cat} (S : Support C) : Prop :=
  ∀ {x z} (f : C.hom x z), S.globe z → S.active f → Split f

/-- The two inert faces cover nonactive maps and coincide exactly over their common boundary. -/
structure GlobeFaces {C : Cat} (S : Support C) (z w : C.Obj) where
  face : Bool → C.hom z w
  embedded : ∀ e, S.inert (face e)
  misses : ∀ e, ¬ S.active (face e)
  cover : ∀ {x} (f : C.hom x w), ¬ S.active f → ∃ e, ∃ g, C.mul g (face e) = f
  meet : ∀ {x} (f g : C.hom x z),
    C.mul f (face false) = C.mul g (face true) ↔ f = g ∧ ¬ S.active f

/-- Coordinates on the wreath product of the simplex category with C. -/
structure Coordinates {C D : Cat} (S : Support C) (R : Support D) where
  form : Shape C → D.Obj
  bij : Function.Injective form
  all : ∀ d, ∃ x, form x = d
  read : ∀ {x y}, D.hom (form x) (form y) → Hom x y
  one : ∀ x y, Function.Injective (@read x y)
  onto : ∀ {x y} (f : Hom x y), ∃ a, read a = f
  id₁ : ∀ x, (read (D.unit (form x))).outer = Arrow.ident x.len
  id₂ : ∀ x i h, (read (D.unit (form x))).inner i i h = C.unit _
  mul₁ : ∀ {x y z} (a : D.hom (form x) (form y)) (b : D.hom (form y) (form z)),
    (read (D.mul a b)).outer = (read a).outer.comp (read b).outer
  mul₂ : ∀ {x y z} (a : D.hom (form x) (form y)) (b : D.hom (form y) (form z))
    i j k h t u, (read (D.mul a b)).inner i k u = C.mul ((read a).inner i j h) ((read b).inner j k t)
  active : ∀ {x y} (f : D.hom (form x) (form y)), R.active f ↔ Support.Wreath.Active S (read f)
  inert : ∀ {x y} (f : D.hom (form x) (form y)), R.inert f ↔ Support.Wreath.Inert S (read f)
  globe : ∀ x, R.globe (form x) ↔ Support.Wreath.Globe S x

/-- All finite Θ categories, with no factorization or collapse hypotheses. -/
theorem theta_coordinates :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n)) (D : ∀ n, Nat → (C n).Obj)
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, D n 0 = (C n).pt) ∧
      (∀ n j, D (n+1) (j+1) = (w n).form ⟨1,fun _ => D n j⟩) ∧
      (∀ n x, (S n).globe x ↔ ∃ j, j ≤ n ∧ x = D n j) ∧
      (∀ n x, ∃ f : (C n).hom (D n n) x, (S n).active f ∧ ∀ g, (S n).active g → f = g) ∧
      (∀ n, Collapse (C n) (S n) ∧ GlobeSplit (S n)) ∧
      (∀ n j, j < n → Nonempty (GlobeFaces (S n) (D n j) (D n (j+1)))) := by sorry

end WeakUnits.Theta

namespace WeakUnits.Theta.Site
/-- A contravariant diagram of sets. -/
structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t

end WeakUnits.Theta.Site

namespace WeakUnits.Theta.GlobeFaces
open Site
variable {C : Cat} {S : Support C} {z w : C.Obj}

/-- A value on every nonactive map to w, including all its restrictions. -/
structure BoundaryValues (S : Support C) (w : C.Obj) (K : SetPre C) where
  val : ∀ {x} (f : C.hom x w), ¬ S.active f → K.obj x
  natural : ∀ {x y} (f : C.hom y w) (g : C.hom x y) h k,
    val (C.mul g f) k = K.res g (val f h)

/-- The labelling takes the prescribed values on the two faces. -/
def Matches (d : GlobeFaces S z w) {K : SetPre C} (p : Bool → K.obj z)
    (l : BoundaryValues S w K) := ∀ e, l.val (d.face e) (d.misses e) = p e

/-- Compatible face values give a unique labelling of the boundary. -/
theorem values (d : GlobeFaces S z w) (K : SetPre C) (p : Bool → K.obj z)
    (h : ∀ {x} (f : C.hom x z), ¬ S.active f → K.res f (p false) = K.res f (p true)) :
    ∃ l : BoundaryValues S w K, d.Matches p l ∧ ∀ l', d.Matches p l' → l' = l := by sorry

end WeakUnits.Theta.GlobeFaces

namespace WeakUnits.Theta.Positive.Unital
namespace Ordinal
/-- The vertices of the ordinal [n]. -/
abbrev Vtx (n : Nat) := Fin (n+1)
end Ordinal

namespace Blocks
open Ordinal (Vtx)
variable {d : Nat} (x : Vtx d → Nat)

/-- The accumulated block lengths with one separator after each block. -/
def offset (x : Vtx d → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => offset x i + (if h : i < d+1 then x ⟨i,h⟩ else 0) + 1

/-- The total expanded length after removing the last separator. -/
def length (x : Vtx d → Nat) := offset x (d+1) - 1

/-- An index lies in a vertex block or at an intervening separator. -/
abbrev IndexAt := (Σ i, Fin (x i)) ⊕ Fin d

/-- The initial vertex of each elementary edge of the expanded ordinal. -/
def address : IndexAt x → Nat
  | .inl p => offset x p.1.val + p.2.val
  | .inr j => offset x j.val + x j.castSucc

/-- The two types of edges partition the new ordinal, including zero repetitions. -/
theorem edge_partition :
    (∀ e, address x e < length x) ∧
    ∀ i : Nat, i < length x → ∃ e, address x e = i ∧ ∀ u, address x u = i → u = e := by sorry

end Blocks
end WeakUnits.Theta.Positive.Unital
