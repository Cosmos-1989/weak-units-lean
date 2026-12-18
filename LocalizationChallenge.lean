module
public import Std
@[expose] public section
/-! # Enriched localization and graphs of translations in simplicial presheaves
The local objects are injectively fibrant and invert each test on mapping spaces.
The unit is monic and induces a trivial fibration into every local object. -/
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
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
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
def Simp.asSpace (X : Simp) : Relative.Space where
  obj := X.obj
  pull a := X.act (Arrow.fromOp a)
  unit := X.ident
  comp a b t := X.comp (Arrow.fromOp a) (Arrow.fromOp b) t
def Sub.asPart (V : Sub X) : Relative.Terminal.Part X.asSpace where
  holds := V.has
  stable a _ h := V.stable (Arrow.fromOp a) h
def Map.range (f : Map X Y) : Sub Y where
  has t := ∃ s, f.app s = t
  stable := by
    rintro _ _ a _ ⟨s,rfl⟩
    exact ⟨_,f.natural a s⟩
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
def Pre.tensor (X : Pre C) (K : Simp) : Pre C where
  obj x := times (X.obj x) K
  act f := ⟨fun t => ((X.act f).app t.1,t.2),fun u t => Prod.ext ((X.act f).natural u t.1) rfl⟩
  ident t := Prod.ext (X.ident t.1) rfl
  comp f g t := Prod.ext (X.comp f g t.1) rfl
variable {X Y Z T : Pre C} {K L : Simp} {m n : Nat}
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
namespace Site
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩
end Site
open Site
def Pre.vary (X : Pre C) (a : Map K L) : Transform (X.tensor K) (X.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ := rfl
def Transform.tensor (a : Transform X Y) (K : Simp) : Transform (X.tensor K) (Y.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f t := Prod.ext (a.natural f t.1) rfl
def Pre.maps (X Y : Pre C) : Simp where
  obj n := Transform (X.tensor (Pasting.simplex n)) Y
  act u t := (X.vary (simplexMap u)).thenMap t
  ident _ := rfl
  comp _ _ _ := rfl
def Transform.into (a : Transform X Y) (T : Pre C) : Map (Y.maps T) (X.maps T) :=
  ⟨fun t => (a.tensor _).thenMap t,fun _ _ => rfl⟩
namespace SmallObject
def Mono (a : Transform X Y) : Prop := ∀ x n, Function.Injective (@(a.val x).app n)
structure Test (C : Cat) where
  src : Pre C
  dst : Pre C
  inc : Transform src dst
  mono : Mono inc
end SmallObject
def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop :=
  ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) →
    (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b
def VerticalTest {X Y : Simp} (f : Map X Y) := Vertical.Anodyne f.range.asPart
def InjectiveFibrant (T : Pre C) : Prop := InjectiveFor VerticalTest T
namespace Positive.Entire.Localization
open SmallObject
variable {I : Type} (J : I → Test C)
structure Local (T : Pre C) : Prop where
  injective : InjectiveFibrant T
  tests : ∀ i, HEquiv ((J i).inc.into T)
theorem functorial :
    ∃ (R : Pre C → Pre C) (F : ∀ {X Y}, Transform X Y → Transform (R X) (R Y))
      (e : ∀ X, Transform X (R X)),
      (∀ X, F (Transform.id X) = Transform.id (R X)) ∧
      (∀ {X Y Z} (f : Transform X Y) (g : Transform Y Z), F (f.thenMap g) = (F f).thenMap (F g)) ∧
      (∀ {X Y} (f : Transform X Y), (e X).thenMap (F f) = f.thenMap (e Y)) ∧
      (∀ X, Mono (e X)) ∧ (∀ X, Local J (R X)) ∧
      ∀ X T, Local J T → TrivialFibration ((e X).into T) := by sorry
theorem with_fillers :
    ∃ (R : Pre C → Pre C) (F : ∀ {X Y}, Transform X Y → Transform (R X) (R Y))
      (e : ∀ X, Transform X (R X))
      (s : ∀ {X} (i : I), Transform (J i).src (R X) → Transform (J i).dst (R X)),
      (∀ X, F (Transform.id X) = Transform.id (R X)) ∧
      (∀ {X Y Z} (f : Transform X Y) (g : Transform Y Z), F (f.thenMap g) = (F f).thenMap (F g)) ∧
      (∀ {X Y} (f : Transform X Y), (e X).thenMap (F f) = f.thenMap (e Y)) ∧
      (∀ X, Mono (e X)) ∧ (∀ X, Local J (R X)) ∧
      (∀ X i (a : Transform (J i).src (R X)), (J i).inc.thenMap (s i a) = a) ∧
      (∀ {X Y} (f : Transform X Y) i (a : Transform (J i).src (R X)),
        (s i a).thenMap (F f) = s i (a.thenMap (F f))) ∧
      ∀ X T, Local J T → TrivialFibration ((e X).into T) := by sorry
end Positive.Entire.Localization
end WeakUnits.Theta

namespace WeakUnits.Pasting
def Coordinates.joint {X Y A : Simp} (p : Map X A) (g : Map X Y) : Map X (Theta.times A Y) :=
  ⟨fun x => (p.app x,g.app x),fun u x => Prod.ext (p.natural u x) (g.natural u x)⟩
/-- The two parametrizations of the input graph give equivalent tests of the output. -/
theorem Translation.section_iff {X A B K L : Simp} (p : Map X A) (q r : Map X B)
    (h : TrivialFibration (Coordinates.joint p q)) (a : Map B A) (s : Map K X) (t : Map L X)
    (b : HEquiv (s.thenMap q)) (c : HEquiv (t.thenMap q))
    (u : Homotopic (s.thenMap p) ((s.thenMap q).thenMap a))
    (v : Homotopic (t.thenMap p) ((t.thenMap q).thenMap a)) :
    HEquiv (s.thenMap r) ↔ HEquiv (t.thenMap r) := by sorry
end WeakUnits.Pasting
