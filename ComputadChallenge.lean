module
public import Std

@[expose] public section

/-!
# Free computads and Segal pasting on Θ₄

Theorem 1.3 from the paper. A strict nerve is specified by unique
extension from the union of inert globes. Its free extensions are
tested against every such nerve. Local simplicial targets satisfy
injective lifting and the parametrized Segal condition. At each
stage the comparison identifies the pushout with a subpresheaf and
satisfies the same parametrized extension test against local targets.

The three-column shape detects an identity wire in the middle of
a horizontal product, including products with an empty outer factor.
The statement permits repeated generators and equal source and
target cells. No generators, boundaries or pushouts are fixed in advance.
-/

namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj

namespace Arrow

variable {m n k l : Nat}

def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h

def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)

def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)

end Arrow
end WeakUnits.Pasting

namespace WeakUnits.Pasting

structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)

theorem PartialMap.ext {f g : PartialMap A Z}
    (e : ∀ {m} (x : X.obj m) (h : A.has x), f.val x h = g.val x h) : f = g := by
  cases f; cases g; dsimp at e
  cases funext fun m => funext fun x => funext (@e m x)
  rfl
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
/-- Postcomposition with a simplicial map. -/
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]

def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
open Cylinder (const)
structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
def HEquiv (a : Map X Y) := ∃ g : Map Y X,
  Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
end WeakUnits.Pasting

namespace WeakUnits.Theta
open WeakUnits.Pasting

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

structure Shape (C : Cat) where
  len : Nat
  slot : Fin len → C.Obj

variable {C : Cat} {m n k : Nat}

def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt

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

def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n

def Inert (f : Arrow m n) : Prop := ∀ i h, f.atV i h = f.first + i

end Support.Ordinal

namespace Support.Wreath
variable {C : Cat} (S : Support C) {X Y Z T : Shape C}

def Active (f : Hom X Y) : Prop :=
  Ordinal.Active f.outer ∧ ∀ i j h, S.active (f.inner i j h)

def Inert (f : Hom X Y) : Prop :=
  Ordinal.Inert f.outer ∧ ∀ i j h, S.inert (f.inner i j h)

def Globe (X : Shape C) : Prop :=
  X.len ≤ 1 ∧ ∀ i, S.globe (X.slot i)

def sum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum w n + w n

def weight (X : Shape C) (i : Nat) : Nat :=
  if h : i < X.len then S.size (X.slot ⟨i,h⟩) else 0

def size (X : Shape C) := X.len + sum (weight S X) X.len

end Support.Wreath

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

structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)
def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
/-- Extension against all objectwise monomorphisms satisfying an
additional test P, such as objectwise weak equivalence. -/
def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop :=
  ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) →
    (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b
end WeakUnits.Theta
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z A B : Simp} {U V : Sub K} {n : Nat}
namespace Track
abbrev slab (K : Simp) := times K (simplex 1)
def line (U : Sub K) : Sub (slab K) where
  has t := U.has t.1
  stable u _ h := U.stable u h
def along (p : PartialMap (line U) X) (i : Fin 2) : PartialMap U X :=
  ⟨fun x h => p.val (x,const i _) h,fun u x h => p.natural u (x,const i _) h⟩
theorem mono (u : Below U V) : Below (line U) (line V) := fun t h => u t.1 h
end Track
open Track
namespace PathObject
def ExtendAt (X : Simp) (i : Fin 2) (u : Below U V) :=
  ∀ (a : PartialMap (line U) X) (b : PartialMap V X), along a i = b.restr u →
    ∃ d : PartialMap (line V) X, d.restr (mono u) = a ∧ along d i = b
end PathObject
open PathObject
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace Functions
def change (a : Map X Y) (b : Map A B) : Map (functions Y A) (functions X B) where
  app t :=
    { app := fun x => b.app (t.app (a.app x.1,x.2))
      natural := fun u x =>
        (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl
def pre (a : Map X Y) (A) := change a (identity A)
end Functions
/-- Homotopy extension from either end of a cylinder, for all inclusions. -/
def CylinderKan (X : Simp) : Prop :=
  ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u
/-- Weak equivalences are detected by mapping into Kan complexes. -/
def WeakMap (f : Map X Y) : Prop :=
  ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)

end WeakUnits.Pasting

namespace WeakUnits.Theta.Site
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
structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)
def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩
def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s
variable {A B D : Part X}
structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s),
    val (X.res f s) (A.stable f h) = K.res f (val s h)
namespace Label
def post (a : Label A K) (p : NatMap K L) : Label A L where
  val x h := p.app (a.val x h)
  natural f x h := by rw [a.natural,p.natural]
def restr (b : Label B K) (h : Below A B) : Label A K where
  val x e := b.val x (h x e)
  natural f x e := b.natural f _ (h x e)
end Label
/-- Restricting on the horizontal side gives the diagonal filler condition. -/
def Lifts (p : NatMap K L) (h : Below A B) : Prop :=
  ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b
variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}
def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C where
  obj x := Pasting.PartialMap V (T.obj x)
  res f s := s.post (T.act f)
  ident _ := Pasting.PartialMap.ext fun _ _ => T.ident _
  comp f g _ := Pasting.PartialMap.ext fun _ _ => T.comp f g _
def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) where
  app s := Pasting.PartialMap.restr s u
  natural _ _ := rfl
def Exact (T : Pre C) (A B : Part X) : Prop :=
  ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h
structure UniqueOn (K : SetPre C) (A B : Part X) : Prop where
  inc : Below A B
  onto : ∀ p : Label A K, ∃ q : Label B K, q.restr inc = p
  one : ∀ p q : Label B K, p.restr inc = q.restr inc → p = q
end WeakUnits.Theta.Site

namespace WeakUnits.Theta.Site
def discrete (C : Cat) (E : Type) : SetPre C :=
  ⟨fun _ => E,fun _ => id,fun _ => rfl,fun _ _ _ => rfl⟩
end WeakUnits.Theta.Site

namespace WeakUnits.Theta.GlobularTest
open Site
variable {C : Cat} {S : Support C} {L H K : SetPre C}
    {I : Type} {w z : C.Obj}

/-- Membership in the union of all inert globes. -/
def Core (S : Support C) (z : C.Obj) (A : Part (yo z)) : Prop :=
  ∀ {x} (f : C.hom x z), A.has f ↔
    ∃ y, ∃ a : C.hom x y, ∃ b : C.hom y z, S.globe y ∧ S.inert b ∧ C.mul a b = f

def Strict (S : Support C) (K : SetPre C) : Prop :=
  ∀ z A, Core S z A → UniqueOn K A (full _)

def Local (S : Support C) (T : Pre C) : Prop :=
  InjectiveFor Pasting.WeakMap T ∧ ∀ z A, Core S z A → Exact T A (full _)

/-- The comparison source is identified pointwise. On each shape it
consists of the old sections and one new section for each generator
and active map into the generating globe. -/
structure Pastes (S : Support C) (w : C.Obj) (l : NatMap L H) (t : I → H.obj w) : Prop where
  lower : ∀ x, Function.Injective (@l.app x)
  boundary : ∀ {x} i (f : C.hom x w),
    (∃ a, l.app a = H.res f (t i)) ↔ ¬ S.active f
  separate : ∀ {x} i j (f g : C.hom x w), S.active f → S.active g →
    H.res f (t i) = H.res g (t j) → i = j ∧ f = g
  segal : ∃ A : Part H,
    (∀ {x} (s : H.obj x), A.has s ↔
      (∃ a, l.app a = s) ∨ (∃ i, ∃ f : C.hom x w, H.res f (t i) = s)) ∧
    ∀ T, Local S T → Exact T A (full _)

/-- A universal extension among all strict Segal presheaves on the site. -/
structure Free (d : GlobeFaces S z w) (l : NatMap L H) (t : I → H.obj w)
    (a : I → Bool → L.obj z) : Prop where
  strict : Strict S H
  sides : ∀ i e, H.res (d.face e) (t i) = l.app (a i e)
  universal : ∀ {M}, Strict S M →
    ∀ (p : NatMap L M) (b : I → M.obj w), (∀ i e, M.res (d.face e) (b i) = p.app (a i e)) →
    ∃ q : NatMap H M, (∀ {x} (v : L.obj x), q.app (l.app v) = p.app v) ∧
      (∀ i, q.app (t i) = b i) ∧ ∀ r : NatMap H M,
      (∀ {x} (v : L.obj x), r.app (l.app v) = p.app v) → (∀ i, r.app (t i) = b i) → r = q

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.GlobularTest
open Site
variable {C : Cat} {S : Support C} {w z : C.Obj} {L : SetPre C} {I : Type}

/-- The free extension exists and every solution of the universal
property satisfies the conclusion of the pasting theorem. -/
def Attaches (d : GlobeFaces S z w) (a : I → Bool → L.obj z) :=
  (∃ (H : SetPre C) (l : NatMap L H) (t : I → H.obj w), Free d l t a) ∧
    ∀ {H : SetPre C} (l : NatMap L H) (t : I → H.obj w), Free d l t a → Pastes S w l t

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.GlobularTest
open Pasting Site
variable {C D : Cat} {S : Support C} {R : Support D}

def columnRow (x : C.Obj) (m : Nat) : Shape C := ⟨m,fun _ => x⟩

/-- The total and middle restrictions of a row of three identical
columns. Both use identity maps inside each crossed column. -/
structure ThreeColumns (w : Coordinates S R) (x : C.Obj) where
  total : D.hom (w.form (columnRow x 1)) (w.form (columnRow x 3))
  middle : D.hom (w.form (columnRow x 1)) (w.form (columnRow x 3))
  first : (w.read total).outer.first = 0
  last : (w.read total).outer.last = 3
  position : ∀ i h, (w.read middle).outer.atV i h = i+1
  same : ∀ i j h, (w.read total).inner i j h = C.unit x
  sameMid : ∀ i j h, (w.read middle).inner i j h = C.unit x

/-- No boxes are missing altogether, and a middle column that lies
in the one-skeleton already lies in the zero-skeleton. -/
def ThreeColumns.Full {w : Coordinates S R} {x : C.Obj} (d : ThreeColumns w x)
    {O L H : SetPre D} (l : NatMap O L) (m : NatMap L H)
    (p : H.obj (w.form (columnRow x 1))) : Prop :=
  (¬ ∃ t, m.app t = p) ∧
    ∀ u, H.res d.total u = p → ∀ t, m.app t = H.res d.middle u → ∃ b, l.app b = t

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj}
    {v y u : D.Obj} {L H : SetPre D} {I : Type}

/-- The two cells agree on both codimension-one faces. -/
def Parallel (d : GlobeFaces R y u) (p : I → Bool → H.obj u) :=
  ∀ i e, H.res (d.face e) (p i false) = H.res (d.face e) (p i true)

/-- A two-generator has two nonidentity parallel one-cells as sides. -/
def Positive (d : GlobeFaces R y u) (l : NatMap L H) (p : I → Bool → H.obj u) :=
  Parallel d p ∧ ∀ i e, ¬ ∃ a, l.app a = p i e

/-- A three-generator has two parallel, full two-cells as sides. -/
def Admissible (r : ThreeColumns w x)
    (d : GlobeFaces R y (w.form (columnRow x 1))) {O : SetPre D}
    (l : NatMap O L) (m : NatMap L H) (p : I → Bool → H.obj (w.form (columnRow x 1))) :=
  Parallel d p ∧ ∀ i e, r.Full l m (p i e)

/-- Perform the three free attachments. At each step the lower
skeleton can be *any* model of the preceding universal properties. -/
structure Tower (r : ThreeColumns w x)
    (d : GlobeFaces R v y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) : Prop where
  first : ∀ (O E : Type) (a : E → Bool → O), Attaches (L := discrete D O) d a
  second : ∀ {O E : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ (B : Type) (b : B → Bool → L.obj y), Positive d l b → Attaches f b
  third : ∀ {O E : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ {B : Type} {b : B → Bool → L.obj y}, Positive d l b →
    ∀ {H : SetPre D} {m : NatMap L H} {s : B → H.obj (w.form (columnRow x 1))},
    Free f m s b → ∀ (J : Type) (c : J → Bool → H.obj (w.form (columnRow x 1))),
      Admissible r f l m c → Attaches g c

/-- Theorem 1.3. Starting at a point, take the iterated wreath
categories with their active and inert maps. In dimension four
use the ordinary globes and the three-column test for fullness. -/
theorem theorem_1_3 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g := by sorry

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta

def Split {C : Cat} {x y} (p : C.hom x y) : Prop :=
  ∃ s, C.mul s p = C.unit y

end WeakUnits.Theta

namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {v y u : D.Obj}

/-- Factorization through a globe of dimension at most d. -/
def AtMost (S : Support C) (X : SetPre C) {x} (a : X.obj x) (d : Nat) :=
  ∃ y, S.globe y ∧ S.size y ≤ d ∧ ∃ (f : C.hom x y) (b : X.obj y), X.res f b = a

/-- No generating globe is sent to a lower dimension. -/
def KeepsGenerators (S : Support C) (X : SetPre C) {x} (a : X.obj x) :=
  ∀ {g} (f : C.hom g x), S.globe g → S.inert f → ∀ d,
    AtMost S X (X.res f a) d → S.size g ≤ d

/-- A generator is lowered precisely when the label factors through
a globe of smaller dimension. -/
def Drops (S : Support C) (X : SetPre C) {x} (a : X.obj x) :=
  ∃ d, d < S.size x ∧ AtMost S X a d

/-- The specified generating relations suffice for maps into every
strict Segal target, including targets that have no positivity hypothesis. -/
def UniversalQuotient (S : Support C) (X : SetPre C) {x y}
    (p : C.hom x y) (a : X.obj x) :=
  ∀ (Y : SetPre C), Strict S Y → ∀ b : Y.obj x,
    (∀ {g} (i : C.hom g x), S.globe g → S.inert i →
      Drops S X (X.res i a) → Drops S Y (Y.res i b)) ↔
    ∃ c : Y.obj y, Y.res p c = b ∧ ∀ c', Y.res p c' = b → c' = c

def ReductionTest (S : Support C) (X : SetPre C) :=
  (∀ {x} (a : X.obj x), KeepsGenerators S X a →
    ∀ {g} (f : C.hom g x), S.globe g → ∀ d,
      AtMost S X (X.res f a) d ↔ AtMost S (yo x) f d) ∧
  ∀ {x} (a : X.obj x), ∃ (y : C.Obj) (p : C.hom x y) (b : X.obj y),
    Split p ∧ S.active p ∧ KeepsGenerators S X b ∧ X.res p b = a ∧
    UniversalQuotient S X p a ∧
    (∀ {w} (q : C.hom x w) (c : X.obj w), Split q → KeepsGenerators S X c →
      X.res q c = a → y = w ∧ HEq p q ∧ HEq b c) ∧
    ∀ {z} (c : X.obj z) (f : C.hom x z), KeepsGenerators S X c → X.res f c = a →
      ∃ g : C.hom y z, C.mul p g = f ∧ X.res g c = b ∧ KeepsGenerators S (yo z) g ∧
        ∀ {w} (q : C.hom x w) (e : C.hom w z), Split q →
          KeepsGenerators S (yo z) e → C.mul q e = f → y = w ∧ HEq p q ∧ HEq g e

def FreeReductions (r : ThreeColumns w x)
    (d : GlobeFaces R v y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) :=
  ∀ {O E I J : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ {b : I → Bool → L.obj y}, Positive d l b →
    ∀ {H : SetPre D} {m : NatMap L H} {s : I → H.obj (w.form (columnRow x 1))},
    Free f m s b → ∀ {c : J → Bool → H.obj (w.form (columnRow x 1))},
    Admissible r f l m c → ∀ {T : SetPre D} {k : NatMap H T} {p : J → T.obj u},
    Free g k p c → ReductionTest R L ∧ ReductionTest R H ∧ ReductionTest R T

/-- A single rank drop at a maximal generating globe, carrying the other
generators to embedded globes and equating the two immediate sides. -/
def SingleDeletion (S : Support C) {x y g}
    (i : C.hom g x) (p : C.hom x y) : Prop :=
  S.globe g ∧ S.inert i ∧
  (∀ {t} (j : C.hom t x), S.globe t → S.inert j → ∀ f, C.mul f j = i → S.size t ≤ S.size g) ∧
  Split p ∧ S.size x = S.size y + 1 ∧ Drops S (yo y) (C.mul i p) ∧
  (∀ {t} (j : C.hom t x), S.globe t → S.inert j → ¬ (t = g ∧ HEq j i) → S.inert (C.mul j p)) ∧
  ∀ {t} (q : C.hom g t) (l r : C.hom t g), S.size g = S.size t + 1 →
    C.mul l q = C.unit t → C.mul r q = C.unit t → C.mul l (C.mul i p) = C.mul r (C.mul i p)

/-- Intermediate labels and the number of elementary degeneracies. -/
inductive Deletions (S : Support C) (X : SetPre C) :
    {x y : C.Obj} → X.obj x → C.hom x y → X.obj y → Nat → Prop
  | stop {x : C.Obj} (a : X.obj x) (h : KeepsGenerators S X a) :
      Deletions S X a (C.unit x) a 0
  | step {x y z g : C.Obj} {a : X.obj x} {b : X.obj y} {c : X.obj z}
      {p : C.hom x y} {q : C.hom y z} {k : Nat} (i : C.hom g x)
      (s : SingleDeletion S i p) (h : Drops S X (X.res i a)) (e : X.res p b = a)
      (t : Deletions S X b q c k) : Deletions S X a (C.mul p q) c (k+1)

def DeletionTest (S : Support C) : Prop :=
  (∀ {x y} (p : C.hom x y), Split p →
    Deletions S (yo y) p p (C.unit y) (S.size x - S.size y)) ∧
  (∀ (X : SetPre C), ReductionTest S X → ∀ {x y} (a : X.obj x) (p : C.hom x y) (b : X.obj y),
    Split p → KeepsGenerators S X b → X.res p b = a →
      Deletions S X a p b (S.size x - S.size y)) ∧
  ∀ {x y z g w} (i : C.hom g x) (j : C.hom w x) (p : C.hom x y) (q : C.hom x z),
    SingleDeletion S i p → SingleDeletion S j q → ¬ (g = w ∧ HEq i j) →
    ∃ (t : C.Obj) (r : C.hom y t) (s : C.hom z t),
      SingleDeletion S (C.mul j p) r ∧ SingleDeletion S (C.mul i q) s ∧ C.mul p r = C.mul q s

/-- Lemma 5.2 on the same Θ₄ as all three pasting assertions.
The size of a globe is determined by the dimension of the suspension. -/
theorem lemma_5_2 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n x, (S (n+1)).size (susp n x) = (S n).size x + 1) ∧
      (∀ n {x y} (p : (C n).hom x y), Split p → UniversalQuotient (S n) (Site.yo y) p p) ∧
      (∀ n X, (S (n+1)).size ((w n).form X) = Support.Wreath.size (S n) X) ∧
      (∀ n, DeletionTest (S n)) ∧
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g ∧ FreeReductions r d f g := by sorry

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.CutMaps
structure Thin where
  Obj : Type
  le : Obj → Obj → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

/-- A functor between thin categories. -/
structure Map (X Y : Thin) where
  app : X.Obj → Y.Obj
  mono : ∀ {x y}, X.le x y → Y.le (app x) (app y)

variable {X Y Z : Thin}
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩
namespace Nerve
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans
abbrev Simplex (X : Thin) (n : Nat) := Map (ordinal n) X
end Nerve
end WeakUnits.CutMaps

namespace WeakUnits.Relative
open CutMaps CutMaps.Nerve
abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)
end WeakUnits.Relative

namespace WeakUnits.Theta.Descent
open CutMaps CutMaps.Nerve Pasting
variable {m n : Nat}
def ordinalOp (a : Arrow m n) : Relative.Op m n where
  app i := ⟨a.atV i.val (Nat.le_of_lt_succ i.isLt),Nat.lt_succ_of_le (a.bound _ _)⟩
  mono h := a.mono _ _ _ _ h
end WeakUnits.Theta.Descent

namespace WeakUnits.Join
open CutMaps
structure FiniteOrder (B : Thin) : Prop where
  antisymm : ∀ x y, B.le x y → B.le y x → x = y
  finite : ∃ l : List B.Obj, ∀ x, x ∈ l

def sub (C : Thin) (P : C.Obj → Prop) : Thin where
  Obj := {x : C.Obj // P x}
  le x y := C.le x.val y.val
  refl _ := C.refl _
  trans a b := C.trans a b

namespace Nerves
open CutMaps.Nerve Theta.Descent Pasting
def simp (I : Thin) : Simp where
  obj := Simplex I
  act u s := thenMap (ordinalOp u) s
  ident _ := rfl
  comp _ _ _ := rfl
end Nerves
end WeakUnits.Join

namespace WeakUnits.Pasting
def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl
namespace Fillers
def terminate (X : Simp) : Map X (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
end Fillers
end WeakUnits.Pasting

namespace WeakUnits.Theta.Collapse
variable {C : Cat}
structure TopGlobe (S : Support C) where
  obj : C.Obj
  globe : S.globe obj
  arrow : ∀ y, C.hom obj y
  active : ∀ y, S.active (arrow y)
end WeakUnits.Theta.Collapse

namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {v y u : D.Obj}

/-- All presentations over one principal arrow, with refinement by actual
active maps. Removing the sole globe gives the proper subdivisions. -/
def SubdivisionsAt (G : Collapse.TopGlobe S) (N : SetPre C)
    (z : N.obj G.obj) (basic : Prop) : Prop :=
  ∃ (B : CutMaps.Thin) (Y : B.Obj → C.Obj) (a : ∀ i, N.obj (Y i)),
    Join.FiniteOrder B ∧
    (∀ i, KeepsGenerators S N (a i) ∧ N.res (G.arrow _) (a i) = z) ∧
    (∀ {q} (b : N.obj q), KeepsGenerators S N b → N.res (G.arrow _) b = z →
      ∃ i, Y i = q ∧ HEq (a i) b) ∧
    (∀ i j, Y i = Y j → HEq (a i) (a j) → i = j) ∧
    (∀ i j, B.le i j ↔ ∃ f : C.hom (Y i) (Y j), S.active f ∧ N.res f (a j) = a i) ∧
    (∀ i j (f g : C.hom (Y i) (Y j)), S.active f → S.active g →
      N.res f (a j) = a i → N.res g (a j) = a i → f = g) ∧
    (∃ i, (∀ j, S.globe (Y j) ↔ j = i) ∧ ∀ j, B.le i j) ∧
    let P := Join.sub B (fun i => ¬ S.globe (Y i))
    (Nonempty P.Obj ↔ ¬ basic) ∧
    (¬ basic → Pasting.WeakMap (Pasting.Fillers.terminate (Join.Nerves.simp P)))

def FreeSubdivisions (G : Collapse.TopGlobe R) (r : ThreeColumns w x)
    (d : GlobeFaces R v y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) :=
  ∀ {O E I J : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ {b : I → Bool → L.obj y}, Positive d l b →
    ∀ {H : SetPre D} {m : NatMap L H} {s : I → H.obj (w.form (columnRow x 1))},
    Free f m s b → ∀ {c : J → Bool → H.obj (w.form (columnRow x 1))},
    Admissible r f l m c → ∀ {T : SetPre D} {k : NatMap H T} {p : J → T.obj u},
    Free g k p c → ∀ z : T.obj G.obj, SubdivisionsAt G T z
      ((∃ o, k.app (m.app (l.app o)) = z) ∨
       (∃ i, T.res (G.arrow _) (k.app (m.app (t i))) = z) ∨
       (∃ i, T.res (G.arrow _) (k.app (s i)) = z) ∨
       (∃ i, T.res (G.arrow _) (p i) = z))

/-- Proposition 4.3 for all free models on the same site as Theorem 1.3.
The proper nerve of every composite is weakly contractible. -/
theorem proposition_4_3 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n x, (S (n+1)).size (susp n x) = (S n).size x + 1) ∧
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g ∧
        ∃ G : Collapse.TopGlobe (S 4), G.obj = susp 3 (susp 2 (susp 1 (susp 0 (C 0).pt))) ∧
          (∀ y (p : (C 4).hom G.obj y), (S 4).active p → p = G.arrow y) ∧
          FreeSubdivisions G r d f g := by sorry

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta
structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.hom x y → D.hom (obj x) (obj y)
  ident : ∀ x, map (C.unit x) = D.unit (obj x)
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z), map (C.mul f g) = D.mul (map f) (map g)

variable {C D : Cat}

namespace Fun
variable (F : Fun C D) {X Y Z : Shape C}

def onShape (X : Shape C) : Shape D := ⟨X.len,fun i => F.obj (X.slot i)⟩

end Fun

structure Reduction (C D : Cat) where
  r : Fun C D
  i : Fun D C
  toLower : ∀ {x y}, C.hom x (i.obj y) → D.hom (r.obj x) y
  toHigher : ∀ {x y}, D.hom (r.obj x) y → C.hom x (i.obj y)
  lower : ∀ {x y} (f : D.hom (r.obj x) y), toLower (toHigher f) = f
  higher : ∀ {x y} (f : C.hom x (i.obj y)), toHigher (toLower f) = f
  source : ∀ {x y z} (a : C.hom x y) (b : C.hom y (i.obj z)),
    toLower (C.mul a b) = D.mul (r.map a) (toLower b)
  target : ∀ {x y z} (a : C.hom x (i.obj y)) (b : D.hom y z),
    toLower (C.mul a (i.map b)) = D.mul (toLower a) b

namespace Reduction
variable (H : Reduction C D) {X Y : Shape C} {Z W : Shape D}
def projection (x : C.Obj) := H.toHigher (x := x) (D.unit (H.r.obj x))
def counit (y : D.Obj) := H.toLower (y := y) (C.unit (H.i.obj y))

end Reduction

structure FullyFaithful (F : Fun C D) : Prop where
  full : ∀ {x y} (f : D.hom (F.obj x) (F.obj y)), ∃ u : C.hom x y, F.map u = f
  faithful : ∀ {x y}, Function.Injective (@F.map x y)

namespace Site

variable {C D : Cat} {X : SetPre D} {K L : SetPre C} {A B : Part X}

def SetPre.pull (X : SetPre D) (F : Fun C D) : SetPre C where
  obj x := X.obj (F.obj x)
  res f := X.res (F.map f)
  ident s := by rw [F.ident,X.ident]
  comp f g s := by rw [F.comp,X.comp]

end Site

namespace Collapse
open Site
variable {C : Cat}
def Nondegenerate (S : Support C) (X : SetPre C) {x : C.Obj} (a : X.obj x) : Prop :=
  ∀ {y} (p : C.hom x y), Split p → ∀ b, X.res p b = a → S.size x ≤ S.size y

end Collapse
end WeakUnits.Theta

namespace WeakUnits.Theta.GlobularTest
open Site Collapse
noncomputable section
variable {C D : Cat}

/-- A comparison of the categories of factorizations before imposing
any restriction on their first maps. The final two clauses test both
equations of a morphism, for arbitrary presheaves and labels. -/
structure ProjectionTest (S : Support C) (T : Support D) (R : Reduction D C) : Prop where
  full : FullyFaithful R.i
  injective : Function.Injective R.i.obj
  split : ∀ x, Split (R.projection x)
  globe : ∀ y, T.globe (R.i.obj y) ↔ S.globe y
  active : ∀ {y z} (g : C.hom y z), T.active (R.i.map g) ↔ S.active g
  expand : ∀ {x y} (f : C.hom (R.r.obj x) y),
    R.toHigher (x := x) f = D.mul (R.projection x) (R.i.map f)
  detects : ∀ {x y} (f : C.hom (R.r.obj x) y), Split (R.toHigher (x := x) f) ↔ Split f
  reduced : ∀ (X : SetPre C) {y} (b : X.obj y),
    Nondegenerate T (X.pull R.r) (x := R.i.obj y) (X.res (R.counit y) b) ↔
      Nondegenerate S X b
  shapes : ∀ (X : SetPre C) {u} (a : (X.pull R.r).obj u),
    Nondegenerate T (X.pull R.r) a → ∃ y, R.i.obj y = u
  labels : ∀ (X : SetPre C) (y) (c : (X.pull R.r).obj (R.i.obj y)),
    ∃ b : X.obj y, X.res (R.counit y) b = c ∧ ∀ d, X.res (R.counit y) d = c → d = b
  read : ∀ (X : SetPre C) {x y} (f : C.hom (R.r.obj x) y) (b : X.obj y),
    (X.pull R.r).res (R.toHigher (x := x) f) (X.res (R.counit y) b) = X.res f b
  maps : ∀ {x y z} (f : C.hom (R.r.obj x) y) (g : C.hom (R.r.obj x) z) (t : C.hom y z),
    D.mul (R.toHigher (x := x) f) (R.i.map t) = R.toHigher (x := x) g ↔ C.mul f t = g
  triangles : ∀ (X : SetPre C) {y z} (t : C.hom y z) (b : X.obj y) (c : X.obj z),
    (X.pull R.r).res (R.i.map t) (X.res (R.counit z) c) = X.res (R.counit y) b ↔
      X.res t c = b

/-- The shape projection in all dimensions, normalized by its
action on each slot of a wreath shape. -/
theorem projection_test :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))) (r : ∀ n, Reduction (C (n+1)) (C n)),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n X, (S (n+1)).size ((w n).form X) = Support.Wreath.size (S n) X) ∧
      ((r 0).i.obj (C 0).pt = (C 1).pt) ∧
      (∀ n X, (r (n+1)).i.obj ((w n).form X) = (w (n+1)).form ((r n).i.onShape X)) ∧
      (∀ n X, (r (n+1)).r.obj ((w (n+1)).form X) = (w n).form ((r n).r.onShape X)) ∧
      ∀ n, ProjectionTest (S n) (S (n+1)) (r n) := by sorry

end
end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.GlobularTest
open Site Collapse
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {y u : D.Obj}
/-- The three extensions use exactly the same admissibility conditions
and the same universal properties as the pasting theorem. -/
structure FreeComputad (r : ThreeColumns w x)
    (d : GlobeFaces R D.pt y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) where
  O : Type
  E : Type
  I : Type
  J : Type
  a : E → Bool → O
  L : SetPre D
  l : NatMap (discrete D O) L
  t : E → L.obj y
  paths : Free d l t a
  b : I → Bool → L.obj y
  pos : Positive d l b
  H : SetPre D
  m : NatMap L H
  s : I → H.obj (w.form (columnRow x 1))
  plane : Free f m s b
  c : J → Bool → H.obj (w.form (columnRow x 1))
  adm : Admissible r f l m c
  T : SetPre D
  k : NatMap H T
  v : J → T.obj u
  space : Free g k v c

variable {r : ThreeColumns w x} {d : GlobeFaces R D.pt y}
    {f : GlobeFaces R y (w.form (columnRow x 1))} {g : GlobeFaces R (w.form (columnRow x 1)) u}

/-- These tests refer to the final nerves. In particular no maps of
the intermediate skeletons and no choices of lifts are supplied. -/
def TakesNames (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T) : Prop :=
  (∀ i, ∃ j, F.app (x := D.pt) (P.k.app (P.m.app (P.l.app i))) =
    Q.k.app (Q.m.app (Q.l.app j))) ∧
  (∀ i, ∃ j, F.app (P.k.app (P.m.app (P.t i))) = Q.k.app (Q.m.app (Q.t j))) ∧
  (∀ i, ∃ j, F.app (P.k.app (P.s i)) = Q.k.app (Q.s j)) ∧
  ∀ i, ∃ j, F.app (P.v i) = Q.v j

def UniqueLifts (r : ThreeColumns w x) (d : GlobeFaces R D.pt y)
    (f : GlobeFaces R y (w.form (columnRow x 1))) (g : GlobeFaces R (w.form (columnRow x 1)) u) : Prop :=
  ∀ (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T), TakesNames P Q F →
    (∀ {a b} (h : D.hom a b), R.active h →
      ∀ (p : P.T.obj a) (q : Q.T.obj b), Q.T.res h q = F.app p →
        ∃ z, (P.T.res h z = p ∧ F.app z = q) ∧
          ∀ z', P.T.res h z' = p → F.app z' = q → z' = z) ∧
    ∀ {a} (p : P.T.obj a), Nondegenerate R P.T p ↔ Nondegenerate R Q.T (F.app p)

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.GlobularTest
open Site
variable {D : Cat} {B H B' H' K L : SetPre D} {I I' : Type} {z : D.Obj}
    {l : NatMap B H} {l' : NatMap B' H'} {t : I → H.obj z} {t' : I' → H'.obj z}
    {v : NatMap K L}
/-- An extension operator for the union of a lower skeleton and
the generating disks, with prescribed values after applying v. -/
structure Rule (l : NatMap B H) (t : I → H.obj z) (v : NatMap K L) where
  src : Part H
  membership : ∀ {x} (s : H.obj x), src.has s ↔
    (∃ a, l.app a = s) ∨ (∃ i, ∃ f : D.hom x z, H.res f (t i) = s)
  fill : Label src K → NatMap H L → NatMap H K
  boundary : ∀ a b {x} (s : H.obj x) h, (fill a b).app s = a.val s h
  prescribed : ∀ (a : Label src K) (b : NatMap H L),
    (∀ {x} (s : H.obj x) h, v.app (a.val s h) = b.app s) →
      ∀ {x} (s : H.obj x), v.app ((fill a b).app s) = b.app s

/-- Every commuting square of input data gives strictly commuting
extensions. Both the boundary labels and the prescribed map may vary. -/
def Rule.Natural (E : Rule l t v) (G : Rule l' t' v) (f : NatMap H H') : Prop :=
  ∃ m : ∀ {x} (s : H.obj x), E.src.has s → G.src.has (f.app s),
    ∀ (a : Label E.src K) (a' : Label G.src K) (b : NatMap H L) (b' : NatMap H' L),
      (∀ {x} (s : H.obj x) h, a.val s h = a'.val (f.app s) (m s h)) →
      (∀ {x} (s : H.obj x), b'.app (f.app s) = b.app s) →
      ∀ {x} (s : H.obj x), (E.fill a b).app s = (G.fill a' b').app (f.app s)

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.GlobularTest
open Site Collapse
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {y u : D.Obj}
    {r : ThreeColumns w x} {d : GlobeFaces R D.pt y}
    {f : GlobeFaces R y (w.form (columnRow x 1))} {g : GlobeFaces R (w.form (columnRow x 1)) u}
    {K L : SetPre D}
structure Rules (P : FreeComputad r d f g) (v : NatMap K L) where
  first : Rule P.l P.t v
  second : Rule P.m P.s v
  third : Rule P.k P.v v

def Compatible (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T)
    (p : NatMap P.L Q.L) (q : NatMap P.H Q.H) : Prop :=
  (∀ {a} (t : P.L.obj a), q.app (P.m.app t) = Q.m.app (p.app t)) ∧
  (∀ {a} (t : P.H.obj a), F.app (P.k.app t) = Q.k.app (q.app t))

/-- Choose extensions simultaneously for every computad. Their
naturality is required only from the test on the final generators.
There is no prior choice of maps of the smaller free stages. -/
def Simultaneous (r : ThreeColumns w x) (d : GlobeFaces R D.pt y)
    (f : GlobeFaces R y (w.form (columnRow x 1))) (g : GlobeFaces R (w.form (columnRow x 1)) u) :
    Prop :=
  ∀ T, Local R T → ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (j : Pasting.Below U V),
    ∃ E : ∀ P : FreeComputad r d f g, Rules P (test T j),
    ∀ (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T), TakesNames P Q F →
      (E P).third.Natural (E Q).third F ∧
      ∃ p q, Compatible P Q F p q ∧ (E P).first.Natural (E Q).first p ∧
        (E P).second.Natural (E Q).second q ∧
        ∀ p' q', Compatible P Q F p' q' → p' = p ∧ q' = q

theorem natural_attachments :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g ∧ UniqueLifts r d f g ∧ Simultaneous r d f g := by sorry

end WeakUnits.Theta.GlobularTest
