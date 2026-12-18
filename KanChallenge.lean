module
public import Std
@[expose] public section
/-! # A lifting criterion for simplicial homotopy equivalences

We test fibrations by right lifting against the monomorphisms whose
pushout products with every monomorphism lift against all fibrant objects.
Fibrant objects here satisfy the relative cylinder extension test at both
endpoints. A homotopy is allowed to be a finite zigzag. -/
namespace WeakUnits.Pasting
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
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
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
end WeakUnits.Pasting
namespace WeakUnits.CutMaps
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
/-- Order model of the simplicial interval. A simplex consists of an
initial string of false vertices followed by a string of true vertices. -/
def interval : Thin where
  Obj := Bool
  le i j := i = true → j = true
  refl _ := id
  trans a b := fun e => b (a e)
abbrev Simplex (X : Thin) (n : Nat) := Map (ordinal n) X
end Nerve
end WeakUnits.CutMaps
namespace WeakUnits.Relative
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve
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
end WeakUnits.Relative
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
/-- Lifting of the test object against both ends of the simplicial cylinder,
relative to every simplicial subobject. -/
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
end WeakUnits.Join
namespace WeakUnits.Vertical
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
end WeakUnits.Vertical
namespace WeakUnits.Pasting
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
variable {X Y Z : Simp}
def inside (U V : Sub X) : Relative.Terminal.Part V.space where
  holds x := U.has x.val
  stable u _ k := U.stable (Arrow.fromOp u) k
def KanFibration (p : Map Y Z) : Prop :=
  ∀ {X : Simp} {U V : Sub X} (i : Below U V), Vertical.Anodyne (inside U V) → Lifts p i
/-- No fibrancy hypothesis on the base is imposed. -/
theorem KanFibration.trivial_iff {p : Map X Y} (k : KanFibration p) :
    TrivialFibration p ↔ HEquiv p := by sorry
end WeakUnits.Pasting
namespace WeakUnits.Components
universe u
structure Graph (A : Type u) where
  edge : A → A → Prop
  deg : ∀ a, edge a a
variable {A : Type u}
inductive Path (G : Graph A) : A → A → Prop
  | step {a b} : G.edge a b → Path G a b
  | rev {a b} : Path G a b → Path G b a
  | concat {a b c} : Path G a b → Path G b c → Path G a c
end WeakUnits.Components
namespace WeakUnits.Pasting
variable {X Y : Simp}
def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩
def Simp.constant (X : Simp) (x : X.obj 0) (n : Nat) : X.obj n := X.act (Arrow.drop n) x
theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
theorem Arrow.zero : pick (0 : Fin 1) = ident 0 :=
  Arrow.ext fun _ h => (Nat.eq_zero_of_le_zero h).symm
theorem Simp.constant_natural {m n} (X : Simp) (x : X.obj 0) (u : Arrow m n) :
    X.act u (X.constant x n) = X.constant x m := X.comp u _ _
theorem Simp.constant_zero (X : Simp) (x : X.obj 0) : X.constant x 0 = x :=
  (congrArg (fun f => X.act f x) Arrow.zero).trans (X.ident x)
namespace Arc
def atEnd {X : Simp} (u : X.obj 1) (i : Fin 2) := X.act (Cylinder.const i 0) u
theorem constant (a : X.obj 0) (i) : atEnd (X.constant a 1) i = a :=
  (X.constant_natural _ _).trans (X.constant_zero _)
def Still (p : Map X Y) (u : X.obj 1) := ∃ z, p.app u = Y.constant z 1
def graph (p : Map X Y) : Components.Graph (X.obj 0) where
  edge a b := ∃ u, atEnd u 0 = a ∧ atEnd u 1 = b ∧ Still p u
  deg a := ⟨X.constant a 1,constant _ _,constant _ _,_,p.natural _ _⟩
def Rel (p : Map X Y) := Components.Path (graph p)
def Across (p : Map X Y) (a b : X.obj 0) := (graph p).edge a b
/-- A finite undirected path in a fibre gives a single directed edge in that fibre. -/
theorem Rel.compress {p : Map X Y} {a b : X.obj 0} (k : KanFibration p) (h : Rel p a b) :
    Across p a b := by sorry
end Arc
namespace Transport
variable {p : Map X Y}
/-- Coherent lifts indexed by a vertex of the parameter simplex. -/
theorem coherent (k : KanFibration p) (v : Function.Surjective (@p.app 0)) :
    ∃ f : ∀ {n}, Y.obj n → Fin (n+1) → X.obj n,
      (∀ {n} (y : Y.obj n) i, p.app (f y i) = y) ∧
      ∀ {m n} (u : Arrow m n) (y : Y.obj n) (i : Fin (m+1)),
        X.act u (f y ⟨_,Nat.lt_succ_of_le (u.bound i.val (Nat.le_of_lt_succ i.isLt))⟩) =
          f (Y.act u y) i := by sorry
end Transport
end WeakUnits.Pasting
namespace WeakUnits.Theta.Descent
def ordinalOp {m n} (a : Pasting.Arrow m n) : Relative.Op m n where
  app i := ⟨a.atV i.val (Nat.le_of_lt_succ i.isLt),Nat.lt_succ_of_le (a.bound _ _)⟩
  mono h := a.mono _ _ _ _ h
end WeakUnits.Theta.Descent
namespace WeakUnits.Relative
def Space.asSimp (K : Space) : Pasting.Simp where
  obj := K.obj
  act f := K.pull (Theta.Descent.ordinalOp f)
  ident := K.unit
  comp a b t := K.comp (Theta.Descent.ordinalOp a) (Theta.Descent.ordinalOp b) t
end WeakUnits.Relative
namespace WeakUnits.Pasting
variable {X Y A B : Simp}
def KanObject (Y : Simp) : Prop :=
  ∀ {X : Simp} {U V : Sub X} (i : Below U V), Vertical.Anodyne (inside U V) →
    ∀ a : PartialMap U Y, ∃ b : PartialMap V Y, b.restr i = a
def Sub.toSimp (U : Sub X) := U.space.asSimp
def Arc.fibre (p : Map X Y) (y : Y.obj 0) : Sub X where
  has t := p.app t = Y.constant y _
  stable u t h := (p.natural u t).trans ((congrArg (Y.act u) h).trans (Y.constant_natural _ _))
namespace Over
open Arc (fibre)
variable {f : Map X Y} {g : Map A B} (a : Map X A) (b : Map Y B)
  (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))
  {x : A.obj 0} {y : B.obj 0} (w : g.app x = y)
include w in
theorem const_eq (m : Nat) : g.app (A.constant x m) = B.constant y m :=
  (g.natural _ x).trans (congrArg (fun z => B.constant z m) w)
def map : Map (fibre a x).toSimp (fibre b y).toSimp where
  app t := ⟨f.app t.val,(h t.val).trans ((congrArg g.app t.property).trans (const_eq w _))⟩
  natural u t := Subtype.ext (f.natural u t.val)
/-- A square of equivalences between Kan fibrations induces equivalences on fixed fibres. -/
theorem equiv (l : KanFibration a) (k : KanFibration b)
    (u : KanObject A) (v : KanObject B) (e : HEquiv f) (d : HEquiv g) :
    HEquiv (map a b h w) := by sorry
end Over
end WeakUnits.Pasting
namespace WeakUnits.Pasting.Lifting
open Arc (fibre)
variable {K X Y Z : Simp} {U V : Sub K}
def Square (p : Map X Y) (i : Below U V) (b : PartialMap V Y) :=
  ∀ a : PartialMap U X, a.post p = b.restr i →
    ∃ s : PartialMap V X, s.restr i = a ∧ s.post p = b
def Good (P : Y.obj 0 → Prop) (b : PartialMap V Y) :=
  ∀ (x : K.obj 0) h, P (b.val x h)
def Qualified (p : Map X Y) (P : Y.obj 0 → Prop) :=
  ∀ {K : Simp} {U V : Sub K} (i : Below U V) (b : PartialMap V Y), Good P b → Square p i b
def onFibre (p : Map X Y) (q : Map Y Z) (z : Z.obj 0) :
    Map (fibre (p.thenMap q) z).toSimp (fibre q z).toSimp where
  app t := ⟨p.app t.val,t.property⟩
  natural u t := Subtype.ext (p.natural u t.val)
/-- Test a relative extension problem on the fibres over the specified vertices. -/
theorem by_fibres {p : Map X Y} {q : Map Y Z} {P : Z.obj 0 → Prop}
    (k : KanFibration p) (h : KanFibration q) (c : ∀ z, P z → HEquiv (onFibre p q z)) :
    Qualified p (fun y => P (q.app y)) := by sorry
end WeakUnits.Pasting.Lifting
