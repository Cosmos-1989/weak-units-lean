module
public import Std
@[expose] public section
/-!
# Rectangular density on the positive and pure sites
A grid is a product of injective simplex categories. Its image in the
wreath category is built by repeating the same inner tree in each slot.
Both tests use coherent cones.
Left Kan extension along positive maps preserves
monomorphisms and objectwise weak equivalences.
-/
namespace WeakUnits
namespace Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
theorem ext {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
end Arrow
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
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
namespace Graph
def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end Graph
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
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
end Pasting
namespace CutMaps
structure Thin where
  Obj : Type
  le : Obj → Obj → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
structure Map (X Y : Thin) where
  app : X.Obj → Y.Obj
  mono : ∀ {x y}, X.le x y → Y.le (app x) (app y)
variable {X Y Z : Thin}
def constant (X : Thin) {Y : Thin} (y : Y.Obj) : Map X Y :=
  ⟨fun _ => y, fun _ => Y.refl y⟩
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩
namespace Nerve
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans
def interval : Thin where
  Obj := Bool
  le i j := i = true → j = true
  refl _ := id
  trans a b := fun e => b (a e)
abbrev Simplex (X : Thin) (n : Nat) := Map (ordinal n) X
end Nerve
end CutMaps
namespace Relative
open CutMaps CutMaps.Nerve
abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)
def ident (n) : Op n n := ⟨id,fun h => h⟩
structure Space where
  obj : Nat → Type
  pull : ∀ {k n}, Op k n → obj n → obj k
  unit : ∀ {n} (z : obj n), pull (ident n) z = z
  comp : ∀ {j k n} (a : Op j k) (b : Op k n) (z : obj n),
    pull a (pull b z) = pull (thenMap a b) z
namespace Terminal
structure Part (X : Space) where
  holds : ∀ {k}, X.obj k → Prop
  stable : ∀ {m k} (a : Op m k) (x : X.obj k), holds x → holds (X.pull a x)
def endpoint (k : Nat) (b : Bool) : Simplex interval k := constant _ (Y := interval) b
end Terminal
end Relative
namespace Join
open CutMaps CutMaps.Nerve Relative
open Relative.Terminal
def Kan (K : Space) : Prop :=
  ∀ (e : Bool) (Y : Space) (A : Part Y)
    (f : ∀ {k}, Y.obj k → K.obj k)
    (h : ∀ {k} (y : Y.obj k), A.holds y → Simplex interval k → K.obj k),
    (∀ {m k} (a : Op m k) (y : Y.obj k), K.pull a (f y) = f (Y.pull a y)) →
    (∀ {m k} (a : Op m k) (y : Y.obj k) (p : A.holds y) (t : Simplex interval k),
      K.pull a (h y p t) = h (Y.pull a y) (A.stable a y p) (thenMap a t)) →
    (∀ {k} (y : Y.obj k) (p : A.holds y), h y p (endpoint k e) = f y) →
    ∃ H : ∀ {k}, Y.obj k → Simplex interval k → K.obj k,
      (∀ {m k} (a : Op m k) (y : Y.obj k) (t : Simplex interval k),
        K.pull a (H y t) = H (Y.pull a y) (thenMap a t)) ∧
      (∀ {k} (y : Y.obj k) (p : A.holds y) (t : Simplex interval k), H y t = h y p t) ∧
      (∀ {k} (y : Y.obj k), H y (endpoint k e) = f y)
end Join
namespace Vertical
open Relative Relative.Terminal CutMaps.Nerve
variable {X Z K : Space} {A : Part X} {W : Part Z}
structure Partial (A : Part X) (K : Space) where
  val : ∀ {n} (x : X.obj n), A.holds x → K.obj n
  nat : ∀ {m n} (u : Op m n) (x : X.obj n) (h : A.holds x),
    K.pull u (val x h) = val (X.pull u x) (A.stable u _ h)
def Extends (A : Part X) (K : Space) :=
  ∀ p : Partial A K, ∃ f : ∀ {n}, X.obj n → K.obj n,
    (∀ {m n} (u : Op m n) (x : X.obj n), K.pull u (f x) = f (X.pull u x)) ∧
    (∀ {n} (x : X.obj n) (h : A.holds x), f x = p.val x h)
def product (X Z : Space) : Space where
  obj n := X.obj n × Z.obj n
  pull u t := (X.pull u t.1,Z.pull u t.2)
  unit t := Prod.ext (X.unit t.1) (Z.unit t.2)
  comp u v t := Prod.ext (X.comp u v t.1) (Z.comp u v t.2)
def box (A : Part X) (W : Part Z) : Part (product X Z) where
  holds t := A.holds t.1 ∨ W.holds t.2
  stable u _ h := h.imp (A.stable u _) (W.stable u _)
def Anodyne (A : Part X) : Prop :=
  ∀ {K Z : Space} {W : Part Z}, Join.Kan K → Extends (box A W) K
end Vertical
namespace Pasting
variable {k m n : Nat} {X Y : Simp}
def Arrow.fromOp (a : Relative.Op m n) : Arrow m n where
  atV i hi := (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).val
  bound i hi := Nat.le_of_lt_succ (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).isLt
  mono _ _ _ _ h := a.mono h
def Sub.space (V : Sub X) : Relative.Space where
  obj n := {t : X.obj n // V.has t}
  pull a t := ⟨_,V.stable (Arrow.fromOp a) t.property⟩
  unit t := Subtype.ext (X.ident t.val)
  comp a b t := Subtype.ext (X.comp (Arrow.fromOp a) (Arrow.fromOp b) t.val)
def inside (U V : Sub X) : Relative.Terminal.Part V.space where
  holds x := U.has x.val
  stable u _ k := U.stable (Arrow.fromOp u) k
def KanObject (Y : Simp) : Prop :=
  ∀ {X : Simp} {U V : Sub X} (i : Below U V), Vertical.Anodyne (inside U V) →
    ∀ a : PartialMap U Y, ∃ b : PartialMap V Y, b.restr i = a
end Pasting

namespace Theta.Site
open Pasting (Arrow Map simplex)
variable {m n : Nat}
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩
end Theta.Site
namespace Ordinary
universe u v w z

structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)
end Ordinary

/- The homotopy limit over a slice. -/
namespace Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {m n : Nat}
structure Diagram (J : Category.{0,0}) where
  obj : J.Obj → Simp
  res : ∀ {a b}, J.Hom a b → Map (obj b) (obj a)
  unit : ∀ {a n} (t : (obj a).obj n), (res (J.one a)).app t = t
  comp : ∀ {a b c n} (f : J.Hom a b) (g : J.Hom b c) (t : (obj c).obj n),
    (res f).app ((res g).app t) = (res (J.mul f g)).app t
open Theta.Site (simplexMap)
variable {X Y : Simp} {P : Diagram J}
structure String (J : Category.{0,0}) (n : Nat) where
  obj : ∀ i, i ≤ n → J.Obj
  hom : ∀ i j (a : i ≤ j) (b : j ≤ n), J.Hom (obj i (Nat.le_trans a b)) (obj j b)
  unit : ∀ i a, hom i i (Nat.le_refl _) a = J.one (obj _ a)
  comp : ∀ i j k (a : i ≤ j) (b : j ≤ k) (c : k ≤ n),
    J.mul (hom i j a (Nat.le_trans b c)) (hom j k b c) = hom i k (Nat.le_trans a b) c

namespace String
def res (p : String J n) (u : Arrow m n) : String J m where
  obj i h := p.obj _ (u.bound i h)
  hom i j a b := p.hom _ _ (u.mono i j _ _ a) (u.bound j b)
  unit i a := p.unit _ (u.bound i a)
  comp _ _ _ _ _ _ := p.comp _ _ _ _ _ _
variable (p : String J n)

def first := p.obj 0 (Nat.zero_le n)

def front (u : Arrow m n) : J.Hom p.first (p.res u).first :=
  p.hom 0 _ (Nat.zero_le _) (u.bound 0 (Nat.zero_le _))

end String

/-- An n-string is evaluated in the space at its first vertex. Dropping
initial vertices requires transport along the initial segment. -/
structure Cone (P : Diagram J) (X : Simp) where
  val : ∀ {n} (p : String J n), X.obj n → (P.obj p.first).obj n
  natural : ∀ {m n} (u : Arrow m n) (p : String J n) (t : X.obj n),
    (P.obj p.first).act u (val p t) = (P.res (p.front u)).app (val (p.res u) (X.act u t))

namespace Cone

theorem ext {a b : Cone P X} (h : ∀ {n} (p : String J n) (t : X.obj n), a.val p t = b.val p t) :
    a = b := by
  cases a
  cases b
  cases funext fun n => funext fun p => funext (@h n p)
  rfl

def pre (a : Cone P X) (g : Map Y X) : Cone P Y where
  val p t := a.val p (g.app t)
  natural u p t := by rw [a.natural,g.natural]

end Cone

def Diagram.limit (P : Diagram J) : Simp where
  obj n := Cone P (simplex n)
  act u a := a.pre (simplexMap u)
  ident _ := rfl
  comp _ _ _ := rfl
end Bar

/- The iterated wreath category. -/
namespace Theta
open Pasting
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
structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.hom x y → D.hom (obj x) (obj y)
  ident : ∀ x, map (C.unit x) = D.unit (obj x)
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z), map (C.mul f g) = D.mul (map f) (map g)
structure Shape (C : Cat) where
  len : Nat
  slot : Fin len → C.Obj

variable {C : Cat} {m n k : Nat}

def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt

theorem cross_id {i j : Fin m} (h : Cross (Arrow.ident m) i j) : i = j :=
  Fin.ext (Nat.le_antisymm h.1 (Nat.le_of_lt_succ h.2))

theorem self (i : Fin m) : Cross (Arrow.ident m) i i := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩

theorem same_slot {f : Arrow m n} {i i' : Fin m} {j : Fin n}
    (a : Cross f i j) (b : Cross f i' j) : i = i' := by
  have bound {r s} (h : Cross f r j) (k : Cross f s j) : s.val ≤ r.val := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (f.mono _ _ _ _ lt) k.1) h.2
  exact Fin.ext (Nat.le_antisymm (bound b a) (bound a b))

theorem compose_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {j : Fin n} {l : Fin k}
    (a : Cross f i j) (b : Cross g j l) : Cross (f.comp g) i l :=
  ⟨Nat.le_trans (g.mono _ _ _ _ a.1) b.1,
    Nat.lt_of_lt_of_le b.2 (g.mono _ _ _ _ a.2)⟩

theorem slot_exists {g : Arrow n k} (l : Fin k) (p q : Nat)
    (hp : p ≤ n) (hq : q ≤ n) (lo : g.atV p hp ≤ l.val) (hi : l.val < g.atV q hq) :
    ∃ j : Fin n, p ≤ j.val ∧ j.val < q ∧ Cross g j l := by
  induction q with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ (Nat.zero_le _)) lo) hi)
  | succ q ih =>
    have hq' := Nat.le_of_lt (show q < n from hq)
    by_cases last : l.val < g.atV q hq'
    · obtain ⟨j,h,k,b⟩ := ih hq' last
      exact ⟨j,h,Nat.lt_succ_of_lt k,b⟩
    have le : p ≤ q := by
      apply Nat.le_of_not_gt
      intro lt
      exact Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ lt) lo) hi
    exact ⟨⟨q,hq⟩,le,Nat.lt_succ_self _,Nat.le_of_not_gt last,hi⟩

theorem split_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {l : Fin k}
    (h : Cross (f.comp g) i l) : ∃ j, Cross f i j ∧ Cross g j l := by
  obtain ⟨j,a,b,c⟩ := slot_exists (g := g) l _ _ (f.bound _ (Nat.le_of_lt i.isLt))
    (f.bound _ i.isLt) h.1 h.2
  exact ⟨j,⟨a,b⟩,c⟩

structure Hom (X Y : Shape C) where
  outer : Arrow X.len Y.len
  inner : ∀ i j, Cross outer i j → C.hom (X.slot i) (Y.slot j)

variable {X Y Z T : Shape C}

theorem Hom.ext {f g : Hom X Y} (eq : f.outer = g.outer)
    (h : ∀ i j a b, f.inner i j a = g.inner i j b) : f = g := by
  cases f
  cases g
  dsimp at eq h
  subst_vars
  cases funext fun i => funext fun j => funext fun e => h i j e e
  rfl

def unit (X : Shape C) : Hom X X where
  outer := Arrow.ident _
  inner i _ h := (cross_id h) ▸ C.unit (X.slot i)

noncomputable def mul (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  outer := f.outer.comp g.outer
  inner i k h :=
    let j := Classical.choose (split_cross h)
    let pair := Classical.choose_spec (split_cross h)
    C.mul (f.inner i j pair.1) (g.inner j k pair.2)

theorem component (f : Hom X Y) (g : Hom Y Z) (i j k)
    (a : Cross f.outer i j) (b : Cross g.outer j k) (h : Cross (mul f g).outer i k) :
    (mul f g).inner i k h = C.mul (f.inner i j a) (g.inner j k b) := by
  have same (j' : Fin Y.len) (a' : Cross f.outer i j') (b' : Cross g.outer j' k) :
      C.mul (f.inner i j' a') (g.inner j' k b') = C.mul (f.inner i j a) (g.inner j k b) := by
    obtain rfl := same_slot b' b
    rfl
  exact same _ (Classical.choose_spec (split_cross h)).1 (Classical.choose_spec (split_cross h)).2

theorem left (f : Hom X Y) : mul (unit X) f = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i i j (self i) b a).trans (C.left _)

theorem right (f : Hom X Y) : mul f (unit Y) = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i j j b (self j) a).trans (C.right _)

theorem assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) :
    mul (mul f g) h = mul f (mul g h) := by
  refine Hom.ext rfl ?_
  intro i l a b
  obtain ⟨k,fgi,hk⟩ := split_cross (f := f.outer.comp g.outer) (g := h.outer) a
  obtain ⟨j,fi,gj⟩ := split_cross fgi
  erw [component _ _ _ _ _ fgi hk, component _ _ _ _ _ fi gj,
    component f (mul g h) _ _ _ fi (compose_cross gj hk), component g h _ _ _ gj hk]
  exact C.assoc _ _ _

def horizontal (C : Cat) (m : Nat) : Shape C := ⟨m,fun _ => C.pt⟩

/-- The unique lift of an arbitrary outer map to a horizontal shape. -/
def lift (X : Shape C) (f : Arrow X.len m) : Hom X (horizontal C m) :=
  ⟨f,fun i _ _ => C.last (X.slot i)⟩

theorem lift_unique (f : Hom X (horizontal C m)) : f = lift X f.outer :=
  Hom.ext rfl (fun _ _ a _ => C.unique (f.inner _ _ a))

theorem horizontal_ext {f g : Hom X (horizontal C m)} (h : f.outer = g.outer) : f = g :=
  (lift_unique f).trans ((congrArg (lift X) h).trans (lift_unique g).symm)

noncomputable def wreath (C : Cat) : Cat where
  Obj := Shape C
  hom := Hom
  unit := unit
  mul := mul
  left := left
  right := right
  assoc := assoc
  pt := horizontal C 0
  last X := lift X (Graph.collapse _)
  unique := by
    intro X f
    apply horizontal_ext
    apply Arrow.ext
    intro i h
    exact Nat.eq_zero_of_le_zero (f.outer.bound i h)

def base : Cat where
  Obj := Unit
  hom _ _ := Unit
  unit _ := ()
  mul _ _ := ()
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  pt := ()
  last _ := ()
  unique _ := rfl

noncomputable def theta : Nat → Cat
  | 0 => base
  | n+1 => wreath (theta n)

namespace Support.Ordinal
def Inert (f : Arrow m n) : Prop := ∀ i h, f.atV i h = f.first + i
end Support.Ordinal

namespace Positive
def Increasing (f : Arrow m n) :=
  ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj

namespace Increasing

theorem ident (m) : Increasing (Arrow.ident m) := fun _ _ _ _ h => h

theorem comp {f : Arrow m n} {g : Arrow n k} (p : Increasing f) (q : Increasing g) :
    Increasing (f.comp g) := fun _ _ _ _ h => q _ _ _ _ (p _ _ _ _ h)
end Increasing

/-- A wide subcategory, specified without imposing a terminal-object
condition on the restricted category. -/
structure Wide (C : Cat) where
  has : ∀ {x y}, C.hom x y → Prop
  unit : ∀ x, has (C.unit x)
  comp : ∀ {x y z} {f : C.hom x y} {g : C.hom y z}, has f → has g → has (C.mul f g)

def Wide.all (C : Cat) : Wide C := ⟨fun _ => True,fun _ => trivial,fun _ _ => trivial⟩

def Wide.step (W : Wide C) : Wide (wreath C) where
  has f := Increasing (Hom.outer f) ∧ ∀ i j h, W.has (Hom.inner f i j h)
  unit X := by
    refine ⟨Increasing.ident _,?_⟩
    intro i j h
    obtain rfl := cross_id h
    exact W.unit _
  comp := by
    intro X Y Z f g u v
    refine ⟨u.1.comp v.1,?_⟩
    intro i j h
    obtain ⟨b,s,t⟩ := split_cross (f := Hom.outer f) (g := Hom.outer g) h
    erw [component f g i b j s t h]
    exact W.comp (u.2 _ _ _) (v.2 _ _ _)

end Positive
end Theta
namespace Theta.Positive
noncomputable section
open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {x y z : C.Obj} {n m k : Nat}
structure Space (W : Wide C) where
  obj : C.Obj → Simp
  act : ∀ {x y} (f : C.hom x y), W.has f → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x) (W.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (u : W.has f) (v : W.has g)
    (t : (obj z).obj n), (act f u).app ((act g v).app t) = (act (C.mul f g) (W.comp u v)).app t
section
variable {W : Wide C} {D : Cat} {V : Wide D}
/-- A functor of the ambient categories preserving the specified wide subcategories. -/
structure Index (W : Wide C) (V : Wide D) extends Fun C D where
  keep : ∀ {x y} {f : C.hom x y}, W.has f → V.has (map f)
def Space.pull (P : Space V) (F : Index W V) : Space W where
  obj x := P.obj (F.obj x)
  act f h := P.act (F.map f) (F.keep h)
  ident := by
    intro x n t
    have e (f : D.hom (F.obj x) (F.obj x)) (a : V.has f) (b : f = D.unit (F.obj x)) :
        (P.act f a).app t = t := by subst f; exact P.ident _
    exact e _ _ (F.ident _)
  comp := by
    intro x y z n f g h k t
    refine (P.comp _ _ _ _ _).trans ?_
    have e {a b : D.hom (F.obj x) (F.obj z)} (u : V.has a) (v : V.has b) (w : a = b) :
        (P.act a u).app t = (P.act b v).app t := by cases w; rfl
    exact e _ _ (F.comp f g).symm
end

variable {D : Cat} {W : Wide C} {V : Wide D}
structure Subsite (W : Wide C) where
  mem : C.Obj → Prop
  pt : mem C.pt

namespace Subsite
variable (S : Subsite W)
def cat : Cat where
  Obj := {x : C.Obj // S.mem x}
  hom a b := C.hom a.val b.val
  unit x := C.unit x.val
  mul := C.mul
  left := C.left
  right := C.right
  assoc := C.assoc
  pt := ⟨_,S.pt⟩
  last x := C.last x.val
  unique := C.unique

def arrows : Wide S.cat where
  has f := W.has f
  unit x := W.unit x.val
  comp := W.comp
def root : Index S.arrows W where
  obj a := a.val
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := h

def narrow (F : Index V W) (h : ∀ a, S.mem (F.obj a)) : Index V S.arrows where
  obj a := ⟨_,h a⟩
  map f := F.map f
  ident := F.ident
  comp := F.comp
  keep u := F.keep u
end Subsite

/- For each target take all allowed maps from the index. -/
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

structure Slice (F : Index V W) (x : C.Obj) where
  src : D.Obj
  arrow : C.hom (F.obj src) x
  pos : W.has arrow

namespace Slice
variable {a b c d : Slice F x}

structure To (a b : Slice F x) where
  leg : D.hom a.src b.src
  mem : V.has leg
  comm : C.mul (F.map leg) b.arrow = a.arrow

theorem To.ext {f g : To a b} (e : f.leg = g.leg) : f = g := by
  cases f
  cases g
  cases e
  rfl

def unit (a : Slice F x) : To a a where
  leg := D.unit _
  mem := V.unit _
  comm := by rw [F.ident,C.left]

def To.mul (f : To a b) (g : To b c) : To a c where
  leg := D.mul f.leg g.leg
  mem := V.comp f.mem g.mem
  comm := by rw [F.comp,C.assoc,g.comm,f.comm]

def cat (F : Index V W) (x : C.Obj) : Ordinary.Category.{0,0} where
  Obj := Slice F x
  Hom := To
  one := unit
  mul := To.mul
  left f := To.ext (D.left f.leg)
  right f := To.ext (D.right f.leg)
  assoc f g h := To.ext (D.assoc f.leg g.leg h.leg)

def diagram (F : Index V W) (x : C.Obj) (P : Space V) : Bar.Diagram (cat F x) where
  obj a := P.obj a.src
  res f := P.act f.leg f.mem
  unit := P.ident
  comp f g := P.comp _ _ f.mem g.mem
end Slice
namespace Boundary
variable {P : Space W}
def source (t : (P.obj x).obj n) (a : Slice F x) (u : Arrow m n) :=
  (P.act a.arrow a.pos).app ((P.obj x).act u t)

theorem compat (t : (P.obj x).obj n) (u : Arrow m n) {a b : Slice F x} (g : Slice.To a b) :
    (P.act (F.map g.leg) (F.keep g.mem)).app (source t b u) = source t a u := by
  refine (P.comp _ _ _ _ _).trans ?_
  have e (f : C.hom (F.obj a.src) x) (h : W.has f) (r : f = a.arrow) :
      (P.act f h).app ((P.obj x).act u t) = source t a u := by subst f; rfl
  exact e _ _ g.comm

def cone (F : Index V W) (t : (P.obj x).obj n) :
    Bar.Cone (Slice.diagram F x (P.pull F)) (simplex n) where
  val p u := source t p.first u
  natural v p u := ((P.act p.first.arrow p.first.pos).natural v _).symm.trans
    ((congrArg (P.act p.first.arrow p.first.pos).app ((P.obj x).comp v u t)).trans
      (compat t _ (p.front v)).symm)

end Boundary
end
end Theta.Positive
namespace Theta
open Pasting (Arrow)
namespace Positive
noncomputable section
variable {C : Cat} {x y z : C.Obj} {m n k : Nat}
namespace Rect
variable {D : Cat} {V : Wide D} {W : Wide C}

def delta (C : Cat) : Cat where
  Obj := Nat × C.Obj
  hom x y := Arrow x.1 y.1 × C.hom x.2 y.2
  unit _ := (Arrow.ident _,C.unit _)
  mul f g := (f.1.comp g.1,C.mul f.2 g.2)
  left f := Prod.ext rfl (C.left f.2)
  right f := Prod.ext rfl (C.right f.2)
  assoc f g h := Prod.ext rfl (C.assoc f.2 g.2 h.2)
  pt := (0,C.pt)
  last x := (Pasting.Graph.collapse x.1,C.last x.2)
  unique f := Prod.ext (Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.1.bound i h)) (C.unique f.2)

def inj (W : Wide C) : Wide (delta C) where
  has f := Increasing f.1 ∧ W.has f.2
  unit _ := ⟨Increasing.ident _,W.unit _⟩
  comp u v := ⟨u.1.comp v.1,W.comp u.2 v.2⟩

/-- Outer coordinate first. -/
def product : Nat → Cat :=
  Nat.rec base (fun _ C => delta C)
def block (m : Nat) (x : C.Obj) : Shape C := ⟨m,fun _ => x⟩

def uniform (f : Arrow m n) (a : C.hom x y) : Hom (block m x) (block n y) :=
  ⟨f,fun _ _ _ => a⟩

theorem block_unit (m : Nat) (x : C.Obj) :
    uniform (Arrow.ident m) (C.unit x) = unit (block m x) := by
  refine Hom.ext rfl ?_
  intro i j h _
  obtain rfl := cross_id h
  rfl

theorem block_mul (f : Arrow m n) (g : Arrow n k) (a : C.hom x y) (b : C.hom y z) :
    uniform (f.comp g) (C.mul a b) = mul (uniform f a) (uniform g b) := by
  refine Hom.ext rfl ?_
  intro i j _ h
  obtain ⟨l,u,v⟩ := split_cross (f := f) (g := g) h
  exact (component (uniform f a) (uniform g b) i l j u v h).symm

noncomputable def next (F : Index V W) : Index (inj V) W.step where
  obj t := block t.1 (F.obj t.2)
  map f := uniform f.1 (F.map f.2)
  ident t := by
    change uniform (Arrow.ident t.1) (F.map (D.unit t.2)) = _
    rw [F.ident]
    exact block_unit _ _
  comp f g := by
    change uniform (Arrow.comp f.1 g.1) (F.map (D.mul f.2 g.2)) = _
    rw [F.comp]
    exact block_mul _ _ _ _
  keep h := ⟨h.1,fun _ _ _ => F.keep h.2⟩
/-- A leaf of a wreath tree gives a maximal generator. Vertices are maximal
only at a node with no columns. -/
noncomputable def maximal : (n : Nat) → (theta n).Obj → Nat → Prop
  | 0, _, d => d = 0
  | n+1, t, d => (Shape.len t = 0 ∧ d = 0) ∨
      ∃ i d', maximal n (Shape.slot t i) d' ∧ d = d'+1

def Pure (n) (t : (theta n).Obj) := ∃ d, ∀ e, maximal n t e → e = d
end Rect

end
end Positive
end Theta
namespace Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject)
noncomputable section
variable {n : Nat}
theorem point_pure (n : Nat) : Pure n (theta n).pt := by
  cases n with
  | zero => exact ⟨0,fun _ e => e⟩
  | succ n =>
    refine ⟨0,?_⟩
    rintro e (⟨_,h⟩|⟨i,_⟩)
    · exact h
    exact Fin.elim0 i

def trees (n : Nat) (w : Wide (theta n)) : Subsite w := ⟨Pure n,point_pure n⟩
def globe : (n : Nat) → (theta n).Obj → Prop
  | 0, _ => True
  | n+1, x => Shape.len x ≤ 1 ∧ ∀ i, globe n (Shape.slot x i)
def inert : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Inert (Hom.outer f) ∧
      ∀ i j p, inert n (Hom.inner f i j p)
/-- The last field is the rectangular functor. -/
structure Grid (n : Nat) where
  ambient : Wide (theta n)
  axes : Wide (product n)
  row : Index axes ambient

namespace Grid

def point : Grid 0 :=
  ⟨Wide.all _,Wide.all _,⟨⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩⟩

def up (G : Grid n) : Grid (n+1) := ⟨G.ambient.step,inj G.axes,next G.row⟩

def standard : (n : Nat) → Grid n := Nat.rec point (fun _ Q => Q.up)
/-- Inert maps, globes and their inclusions. -/
structure Faces (G : Grid n) where
  maps : Wide (theta n)
  intervals : ∀ {x y} (f : (theta n).hom x y), maps.has f ↔ inert n f
  inc : ∀ {x y} {f : (theta n).hom x y}, maps.has f → G.ambient.has f
  balls : Subsite maps
  objects : ∀ x, balls.mem x ↔ globe n x
  disks : ∀ x, balls.mem x → Pure n x
  rows : ∀ t, Pure n (G.row.obj t)
variable {G : Grid n}
namespace Faces
variable (A : Faces G)

def allFaces : Index A.maps G.ambient where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := A.inc h

def pureFaces : Index (trees n A.maps).arrows (trees n G.ambient).arrows where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := A.inc h

def pureBalls : Index A.balls.arrows (trees n A.maps).arrows :=
  (trees n A.maps).narrow A.balls.root (fun x => A.disks _ x.property)

def pureRows : Index G.axes (trees n G.ambient).arrows :=
  (trees n G.ambient).narrow G.row A.rows

end Faces
variable {C D : Cat} {W : Wide C} {V : Wide D}

/-- The limit uses coherent cones on all strings in the comma category.
The map acts on a simplex by restricting along its first object. -/
def restriction (F : Index V W) (P : Space W) (x : C.Obj) :
    Pasting.Map (P.obj x) (Slice.diagram F x (P.pull F)).limit where
  app t := Boundary.cone F t
  natural v t := Bar.Cone.ext fun p u => congrArg
    (P.act p.first.arrow p.first.pos).app ((P.obj x).comp u v t)

def Dense (F : Index V W) (P : Space W) := ∀ x, HEquiv (restriction F P x)
def PositiveDensity (G : Grid n) (A : G.Faces) :=
  ∀ P : Space G.ambient, (∀ x, KanObject (P.obj x)) →
    Dense A.balls.root (P.pull A.allFaces) → Dense G.row P

def PureDensity (G : Grid n) (A : G.Faces) :=
  ∀ P : Space (trees n G.ambient).arrows, (∀ x, KanObject (P.obj x)) →
    Dense A.pureBalls (P.pull A.pureFaces) → Dense A.pureRows P

/-- Only the objectwise Kan condition and the Segal maps are assumed. -/
theorem lemma_7_2 (n : Nat) :
    Nonempty (standard n).Faces ∧
    ∀ A : (standard n).Faces, PositiveDensity (standard n) A ∧ PureDensity (standard n) A := by sorry
end Grid
end
end Theta.Positive.PureSite.Direct

/- Left Kan extension along positive maps. -/
namespace Theta
open Pasting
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
end Theta

namespace Pasting
open Theta (times)
variable {X Y A B : Simp}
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
/-- Equivalence of the spaces of maps into every Kan object. -/
def KanTest (f : Map X Y) : Prop := ∀ {K}, KanObject K → HEquiv (Functions.pre f K)
end Pasting

namespace Theta.Positive
open Pasting (Map)
variable {C : Cat} {W : Wide C} {T : Pre C}
structure Mor (P Q : Space W) where
  val : ∀ x, Map (P.obj x) (Q.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (h : W.has f) (t : (P.obj y).obj n),
    (val x).app ((P.act f h).app t) = (Q.act f h).app ((val y).app t)

variable {P Q R : Space W}

def Mor.seq (a : Mor P Q) (b : Mor Q R) : Mor P R where
  val x := (a.val x).thenMap (b.val x)
  natural f h t := by simp only [Pasting.Map.thenMap,a.natural,b.natural]

def restrict (W : Wide C) (T : Pre C) : Space W where
  obj := T.obj
  act f _ := T.act f
  ident := T.ident
  comp f g _ _ := T.comp f g

def arrow (W : Wide C) {T' : Pre C} (a : Transform T T') :
    Mor (restrict W T) (restrict W T') where
  val := a.val
  natural f _ t := a.natural f t
end Theta.Positive

namespace Theta.Positive.PureSite.Direct.Grid
open Pasting (KanTest)
noncomputable section
variable {C : Cat}
def LeftKan (W : Wide C) (L : Space W → Pre C) (η : ∀ P, Mor P (restrict W (L P))) :=
  ∀ (P : Space W) (T : Pre C) (a : Mor P (restrict W T)),
    ∃ b : Transform (L P) T, (η P).seq (arrow W b) = a ∧
      ∀ c : Transform (L P) T, (η P).seq (arrow W c) = a → c = b

/-- Weak equivalences are detected by all Kan targets. There is no
fibrancy restriction on either of the two presheaves. -/
def Preserves (W : Wide C) (L : Space W → Pre C) (η : ∀ P, Mor P (restrict W (L P))) :=
  ∀ (P Q : Space W) (a : Mor P Q) (b : Transform (L P) (L Q)),
    (η P).seq (arrow W b) = a.seq (η Q) →
    ((∀ x m, Function.Injective (@(a.val x).app m)) →
      ∀ x m, Function.Injective (@(b.val x).app m)) ∧
    ((∀ x, KanTest (a.val x)) → ∀ x, KanTest (b.val x))

theorem lemma_7_3 (n : Nat) :
    ∃ (L : Space (standard n).ambient → Pre (theta n))
      (η : ∀ P, Mor P (restrict (standard n).ambient (L P))),
      LeftKan (standard n).ambient L η ∧ Preserves (standard n).ambient L η := by sorry

theorem any_extension (n : Nat) (L : Space (standard n).ambient → Pre (theta n))
    (η : ∀ P, Mor P (restrict (standard n).ambient (L P))) :
    LeftKan (standard n).ambient L η → Preserves (standard n).ambient L η := by sorry
end
end Theta.Positive.PureSite.Direct.Grid
end WeakUnits
