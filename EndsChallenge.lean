module
public import Std
@[expose] public section
/-! # Simplicial homotopy ends
Evaluate a string from a to b in the simplicial set F(a,b).
On deleting vertices, transport along the dropped initial and final
segments. Test lifting on ends and restriction of coherent limits. -/
namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
/-- The identity ordinal map. -/
def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
/-- Composition in traversal order. -/
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
end Arrow
/-- A simplicial set with all its operators. -/
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
/-- A map of simplicial sets. -/
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
/-- A simplicial subset. -/
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
/-- Inclusion of simplicial subsets. -/
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- Maps defined on a subobject, written in ambient coordinates. -/
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
/-- Postcomposition with a simplicial map. -/
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
/-- Restriction to a smaller subobject. -/
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
def full (X : Simp) : Sub X where
  has _ := True
  stable _ _ _ := trivial
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
theorem Map.ext {f g : Map X Y} (h : ∀ {n} (x : X.obj n), f.app x = g.app x) : f = g := by
  cases f
  cases g
  cases funext fun n => funext (@h n)
  rfl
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
end WeakUnits.Pasting
namespace WeakUnits.Theta
open Pasting
def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
end WeakUnits.Theta
namespace WeakUnits.Pasting
open Theta (times)
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
abbrev PathObject.path (X : Simp) := functions (simplex 1) X
def PathObject.ev (X : Simp) (i : Fin 2) : Map (PathObject.path X) X where
  app t := t.app (Cylinder.const i _,Arrow.ident _)
  natural u t := t.natural u (Cylinder.const i _,Arrow.ident _)
end WeakUnits.Pasting
namespace WeakUnits.Theta.Site
open Pasting
variable {m n : Nat}
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩
end WeakUnits.Theta.Site
namespace WeakUnits.Ordinary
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
structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)
end WeakUnits.Ordinary
namespace WeakUnits.Bar
open Ordinary Pasting
open Theta.Site (simplexMap)
variable {J K : Category.{0,0}} {m n k : Nat} {X Y : Simp} {U : Sub X}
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
def last := p.obj n (Nat.le_refl n)
def rear (u : Arrow m n) : J.Hom (p.res u).last p.last :=
  p.hom _ n (u.bound m (Nat.le_refl _)) (Nat.le_refl _)
def post (p : String J n) (F : Fun J K) : String K n where
  obj i h := F.obj (p.obj i h)
  hom i j a b := F.map (p.hom i j a b)
  unit i h := by rw [p.unit,F.one]
  comp _ _ _ _ _ _ := by rw [← F.mul,p.comp]
end String
structure Bifunctor (J : Category.{0,0}) where
  obj : J.Obj → J.Obj → Simp
  res : ∀ {a b x y}, J.Hom a x → J.Hom y b → Map (obj x y) (obj a b)
  unit : ∀ {a b n} (t : (obj a b).obj n), (res (J.one a) (J.one b)).app t = t
  comp : ∀ {a b x y d e n} (u : J.Hom a x) (v : J.Hom y b)
    (i : J.Hom x d) (j : J.Hom e y) (t : (obj d e).obj n),
    (res u v).app ((res i j).app t) = (res (J.mul u i) (J.mul j v)).app t
namespace Bifunctor
variable {E F : Bifunctor J}
def atString (E : Bifunctor J) (p : String J n) : Simp := E.obj p.first p.last
def move (E : Bifunctor J) (p : String J n) (u : Arrow m n) :
    Map (E.atString (p.res u)) (E.atString p) := E.res (p.front u) (p.rear u)
structure NatMap (E F : Bifunctor J) where
  val : ∀ a b, Map (E.obj a b) (F.obj a b)
  natural : ∀ {a b x y n} (i : J.Hom a x) (j : J.Hom y b) (z : (E.obj x y).obj n),
    (val a b).app ((E.res i j).app z) = (F.res i j).app ((val x y).app z)
def NatMap.on (f : NatMap E F) (p : String J n) : Map (E.atString p) (F.atString p) :=
  f.val p.first p.last
theorem NatMap.comm (f : NatMap E F) (p : String J n) (u : Arrow m n)
    (z : (E.atString (p.res u)).obj k) :
    (f.on p).app ((E.move p u).app z) = (F.move p u).app ((f.on (p.res u)).app z) :=
  f.natural _ _ z
structure Family (E : Bifunctor J) (U : Sub X) where
  val : ∀ {n} (p : String J n) (t : X.obj n), U.has t → (E.atString p).obj n
  natural : ∀ {m n} (u : Arrow m n) (p : String J n) (t : X.obj n) (h : U.has t),
    (E.atString p).act u (val p t h) =
      (E.move p u).app (val (p.res u) (X.act u t) (U.stable u h))
def Family.pre (a : E.Family (full X)) (g : Map Y X) : E.Family (full Y) where
  val p t _ := a.val p (g.app t) trivial
  natural u p t _ := by erw [a.natural u p (g.app t) trivial,g.natural]
def hoend (E : Bifunctor J) : Simp where
  obj n := E.Family (full (simplex n))
  act u a := a.pre (simplexMap u)
  ident _ := rfl
  comp _ _ _ := rfl
def Family.post (a : E.Family U) (f : NatMap E F) : F.Family U where
  val p t h := (f.on p).app (a.val p t h)
  natural u p t h := ((f.on p).natural u _).symm.trans
    ((congrArg (f.on p).app (a.natural u p t h)).trans (f.comm p u _))
def NatMap.induce (f : NatMap E F) : Map E.hoend F.hoend :=
  ⟨fun a => a.post f,fun _ _ => rfl⟩
variable {f : NatMap E F}
theorem NatMap.trivial (h : ∀ a b, TrivialFibration (f.val a b)) : TrivialFibration f.induce := by sorry
theorem NatMap.invariant (f : NatMap E F)
    (e : ∀ x y i, TrivialFibration (PathObject.ev (E.obj x y) i))
    (k : ∀ x y i, TrivialFibration (PathObject.ev (F.obj x y) i))
    (h : ∀ x y, HEquiv (f.val x y)) : HEquiv f.induce := by sorry
end Bifunctor
structure Diagram (J : Category.{0,0}) where
  obj : J.Obj → Simp
  res : ∀ {a b}, J.Hom a b → Map (obj b) (obj a)
  unit : ∀ {a n} (t : (obj a).obj n), (res (J.one a)).app t = t
  comp : ∀ {a b c n} (f : J.Hom a b) (g : J.Hom b c) (t : (obj c).obj n),
    (res f).app ((res g).app t) = (res (J.mul f g)).app t
variable {P : Diagram J}
/-- An n-string is evaluated in the space at its first vertex. Dropping
initial vertices requires transport along the initial segment. -/
structure Cone (P : Diagram J) (X : Simp) where
  val : ∀ {n} (p : String J n), X.obj n → (P.obj p.first).obj n
  natural : ∀ {m n} (u : Arrow m n) (p : String J n) (t : X.obj n),
    (P.obj p.first).act u (val p t) = (P.res (p.front u)).app (val (p.res u) (X.act u t))
namespace Cone
def pre (a : Cone P X) (g : Map Y X) : Cone P Y where
  val p t := a.val p (g.app t)
  natural u p t := by rw [a.natural,g.natural]
end Cone
def Diagram.limit (P : Diagram J) : Simp where
  obj n := Cone P (simplex n)
  act u a := a.pre (simplexMap u)
  ident _ := rfl
  comp _ _ _ := rfl
def Diagram.reindex (P : Diagram J) (F : Fun K J) : Diagram K where
  obj a := P.obj (F.obj a)
  res f := P.res (F.map f)
  unit t := by rw [F.one]; exact P.unit t
  comp f g t := by rw [F.mul]; exact P.comp _ _ t
def Cone.restrict (a : Cone P X) (F : Fun K J) : Cone (P.reindex F) X where
  val p t := a.val (p.post F) t
  natural u p t := a.natural u (p.post F) t

def Diagram.restrict (P : Diagram J) (F : Fun K J) : Map P.limit (P.reindex F).limit :=
  ⟨fun a => a.restrict F,fun _ _ => rfl⟩
def fullCat (J : Category.{0,0}) (P : J.Obj → Prop) : Category.{0,0} where
  Obj := {x : J.Obj // P x}
  Hom x y := J.Hom x.val y.val
  one x := J.one x.val
  mul := J.mul
  left := J.left
  right := J.right
  assoc := J.assoc

def forget (J : Category.{0,0}) (P : J.Obj → Prop) : Fun (fullCat J P) J :=
  ⟨fun x => x.val,fun f => f,fun _ => rfl,fun _ _ => rfl⟩

structure Reflect (J : Category.{0,0}) (P : J.Obj → Prop) where
  dest : J.Obj → J.Obj
  member : ∀ a, P (dest a)
  unit : ∀ a, J.Hom a (dest a)
  initial : ∀ {a b}, P b → ∀ f : J.Hom a b,
    ∃ g : J.Hom (dest a) b, J.mul (unit a) g = f ∧
      ∀ h, J.mul (unit a) h = f → h = g
namespace Reflect
variable {H : J.Obj → Prop} (R : Reflect J H) (P : Diagram J)
include R in
theorem final : HEquiv (P.restrict (forget J H)) := by sorry
end Reflect
def ident (J : Category.{0,0}) : Fun J J :=
  ⟨id,fun f => f,fun _ => rfl,fun _ _ => rfl⟩

def seq {L : Category.{0,0}} (F : Fun J K) (G : Fun K L) : Fun J L where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one _ := by rw [F.one,G.one]
  mul _ _ := by rw [F.mul,G.mul]

structure Change (F G : Fun J K) where
  val : ∀ a, K.Hom (F.obj a) (G.obj a)
  natural : ∀ {a b} (f : J.Hom a b), K.mul (F.map f) (val b) = K.mul (val a) (G.map f)

namespace Diagram
theorem deformation (F : Fun K J) (G : Fun J K) (a : Change (ident J) (seq G F))
    (b : Change (ident K) (seq F G)) (e : ∀ x, a.val (F.obj x) = F.map (b.val x)) (P : Diagram J) :
    HEquiv (P.restrict F) := by sorry
end Diagram
end WeakUnits.Bar
