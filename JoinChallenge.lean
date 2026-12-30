module
public import Std
@[expose] public section

/-! # The join of the exceptional fibre and the ordinary base
The comparison forgets the points in the ordinary fibres and
retains the exceptional fibre. On nerves, precomposition gives
a homotopy equivalence of function complexes for every test
object satisfying the two endpoint lifting conditions. -/
namespace WeakUnits
namespace Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k : Nat}
def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
end Arrow
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y K L : Simp} {A B : Sub X}
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- Right lifting property of p against the inclusion h. -/
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
namespace Cylinder
def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
end Cylinder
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

namespace Theta
open Pasting (Arrow Simp Map simplex)
def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
end Theta
namespace Pasting
open Theta (times)
open Cylinder (const)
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
namespace PathObject
abbrev path (X : Simp) := functions (simplex 1) X
def ev (X : Simp) (i : Fin 2) : Map (path X) X where
  app t := t.app (const i _,Arrow.ident _)
  natural u t := t.natural u (const i _,Arrow.ident _)
end PathObject
end Pasting

namespace CutMaps
/-- A preorder, considered as a thin category. -/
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
/-- Composition, in the order in which the functors are applied. -/
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩
namespace Nerve
/-- The ordinal [n] indexing an n-simplex. -/
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans
/-- An n-simplex of the nerve of a thin category. -/
abbrev Simplex (X : Thin) (n : Nat) := Map (ordinal n) X
end Nerve
end CutMaps

namespace Relative
open CutMaps CutMaps.Nerve
/-- An ordinal map in the simplex category. -/
abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)
end Relative
namespace Theta.Descent
open Pasting (Arrow)
variable {m n : Nat}
def ordinalOp (a : Arrow m n) : Relative.Op m n where
  app i := ⟨a.atV i.val (Nat.le_of_lt_succ i.isLt),Nat.lt_succ_of_le (a.bound _ _)⟩
  mono h := a.mono _ _ _ _ h
end Theta.Descent
namespace Join
open CutMaps
namespace Nerves
open Pasting (Simp)
open Theta.Descent (ordinalOp)
open CutMaps.Nerve
variable {I J : Thin}
def simp (I : Thin) : Simp where
  obj := Simplex I
  act u s := thenMap (ordinalOp u) s
  ident _ := rfl
  comp _ _ _ := rfl
def map (f : Map I J) : Pasting.Map (simp I) (simp J) :=
  ⟨fun s => thenMap s f,fun _ _ => rfl⟩
end Nerves

structure FiniteOrder (B : Thin) : Prop where
  antisymm : ∀ x y, B.le x y → B.le y x → x = y
  finite : ∃ l : List B.Obj, ∀ x, x ∈ l
def sumLe (A B : Thin) : Sum A.Obj B.Obj → Sum A.Obj B.Obj → Prop
  | .inl a,.inl b => A.le a b
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr a,.inr b => B.le a b
/-- The categorical join with a unique arrow from every left vertex
to every right vertex. Neither side needs to have any objects. -/
def sum (A B : Thin) : Thin where
  Obj := Sum A.Obj B.Obj
  le := sumLe A B
  refl x := by cases x <;> first | exact A.refl _ | exact B.refl _
  trans := by
    intro x y z h e
    cases x <;> cases y <;> cases z <;> simp only [sumLe] at * <;>
      first | contradiction | exact True.intro | exact A.trans h e | exact B.trans h e
/-- A functor on a base with one extra initial object, after puncturing
the fibre there. The specified initial objects are only over B. -/
structure Diagram (A B : Thin) where
  F : B.Obj → Thin
  atBase : ∀ b, Map A (F b)
  up : ∀ {b c}, B.le b c → Map (F b) (F c)
  unit : ∀ b x, (up (B.refl b)).app x = x
  mul : ∀ {a b c} (e : B.le a b) (d : B.le b c) x,
    (up d).app ((up e).app x) = (up (B.trans e d)).app x
  comp : ∀ {b c} (d : B.le b c) x, (up d).app ((atBase b).app x) = (atBase c).app x
  zero : ∀ b, (F b).Obj
  least : ∀ b x, (F b).le (zero b) x

namespace Diagram
open Pasting (Simp HEquiv TrivialFibration)
variable {A B : Thin} (D : Diagram A B)
/-- Keep the exceptional fibre A and all objects in the ordinary fibres. -/
abbrev Object := A.Obj ⊕ (Σ b : B.Obj, (D.F b).Obj)

def relation : D.Object → D.Object → Prop
  | .inl x, .inl y => A.le x y
  | .inl x, .inr ⟨b,y⟩ => (D.F b).le ((D.atBase b).app x) y
  | .inr ⟨a,x⟩, .inr ⟨b,y⟩ => ∃ h : B.le a b, (D.F b).le ((D.up h).app x) y
  | .inr _, .inl _ => False

theorem relation_refl (x) : D.relation x x := by
  rcases x with x | ⟨b,x⟩
  · exact A.refl _
  exact ⟨B.refl _,by rw [D.unit]; exact (D.F b).refl _⟩

theorem relation_trans {x y z} (u : D.relation x y) (v : D.relation y z) : D.relation x z := by
  rcases x with x | ⟨a,x⟩ <;> rcases y with y | ⟨b,y⟩ <;> rcases z with z | ⟨c,z⟩ <;>
    simp only [relation] at u v ⊢ <;> try contradiction
  · exact A.trans u v
  · exact Thin.trans _ (Map.mono _ u) v
  · obtain ⟨e,l⟩ := v
    have p := (D.up e).mono u
    rw [D.comp] at p
    exact Thin.trans _ p l
  obtain ⟨e,l⟩ := u
  obtain ⟨f,r⟩ := v
  have p := (D.up f).mono l
  rw [D.mul] at p
  exact ⟨B.trans e f,Thin.trans _ p r⟩

def total : Thin := ⟨D.Object,D.relation,D.relation_refl,D.relation_trans⟩

def forget : Map D.total (sum A B) where
  app
    | .inl x => .inl x
    | .inr ⟨b,_⟩ => .inr b
  mono := by
    intro x y h
    rcases x with x | ⟨a,x⟩ <;> rcases y with y | ⟨b,y⟩
    · exact h
    · exact True.intro
    · exact False.elim h
    exact Exists.choose h

open Nerves
/-- No nonemptiness assumption on A or B and no requirement that
the transitions preserve the least elements. The test uses the
simplicial mapping spaces into every Kan complex. -/
theorem join_test (b : FiniteOrder B) (K : Simp)
    (h : ∀ i, TrivialFibration (Pasting.PathObject.ev K i)) :
    HEquiv (Pasting.Functions.pre (map D.forget) K) := by sorry
end Diagram
end Join
end WeakUnits
