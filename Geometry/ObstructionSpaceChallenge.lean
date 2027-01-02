module
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! # The obstruction space for a principal presheaf attachment

The index category consists of the actual remaining elements with all maps over
their labels. The input is a path on the old part and both global endpoints.
The conclusion uses the strict space of extensions of this path, the simplicial
homotopy fibre of constants, and the induced map on ordinary fundamental groups.
-/
namespace WeakUnits
namespace Components
universe u v w
structure Graph (A : Type u) where
  edge : A → A → Prop
  deg : ∀ a, edge a a
variable {A : Type u} {D : Type v}
inductive Path (G : Graph A) : A → A → Prop
  | step {a b} : G.edge a b → Path G a b
  | rev {a b} : Path G a b → Path G b a
  | concat {a b c} : Path G a b → Path G b c → Path G a c
def classes (G : Graph A) : Setoid A :=
  ⟨Path G,fun a => .step (G.deg a),.rev,.concat⟩
abbrev Pi (G : Graph A) := Quotient (classes G)
theorem Path.map {G : Graph A} {H : Graph D} {a b}
    (f : A → D) (h : ∀ a b, G.edge a b → H.edge (f a) (f b))
    (p : Path G a b) : Path H (f a) (f b) := by
  induction p with
  | step e => exact .step (h _ _ e)
  | rev _ ih => exact .rev ih
  | concat _ _ ih jh => exact .concat ih jh
end Components
namespace Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k : Nat}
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
variable {X Y K L : Simp} {A B C : Sub X}
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
variable {Z : Simp} {m n : Nat}
theorem Map.ext {f g : Map X Y} (h : ∀ {n} (x : X.obj n), f.app x = g.app x) : f = g := by
  cases f
  cases g
  cases funext fun n => funext (@h n)
  rfl
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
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
variable {U : Sub Y}
def full (X : Simp) : Sub X where
  has _ := True
  stable _ _ _ := trivial
def PartialMap.pull (f : PartialMap A K) (g : Map Y X)
    (h : ∀ {m} (y : Y.obj m), U.has y → A.has (g.app y)) : PartialMap U K where
  val y e := f.val (g.app y) (h y e)
  natural b y hy := by
    have step (z) (hz : A.has z) (e : z = X.act b (g.app y)) :
        f.val z hz = K.act b (f.val (g.app y) (h y hy)) := by
      subst z
      exact f.natural b _ _
    exact step _ (h _ (U.stable b hy)) (g.natural b y)

theorem PartialMap.ext {f g : PartialMap A Z}
    (e : ∀ {m} (x : X.obj m) (h : A.has x), f.val x h = g.val x h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun m => funext fun x => funext (@e m x)
  rfl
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
def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl
open Components
def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩
def Arrow.fromZero {n} (i : Fin (n+1)) : Arrow 1 n where
  atV j _ := if j = 0 then 0 else i.val
  bound _ _ := by split; exact Nat.zero_le _; exact Nat.le_of_lt_succ i.isLt
  mono j k _ _ h := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      cases k with
      | zero => exact (Nat.not_succ_le_zero _ h).elim
      | succ k => exact Nat.le_refl _
theorem Arrow.zero : pick (0 : Fin 1) = ident 0 :=
  Arrow.ext fun _ h => (Nat.eq_zero_of_le_zero h).symm
/- In separate modules Lean assigns a separate nonzero proof to each use
of the endpoint ordinal. State the degeneracy and stability witnesses
explicitly so that collecting the definitions in one file preserves them. -/
section
set_option linter.auxLemma false

theorem Simp.edges._proof_1 (X : Simp) (a : X.obj 0) :
    X.act (Cylinder.const 0 0) (X.act (Arrow.drop 1) a) = a := by
  rw [X.comp]
  exact (congrArg (fun u => X.act u a) Arrow.zero).trans (X.ident a)

theorem Simp.edges._proof_2 (X : Simp) (a : X.obj 0) :
    X.act (Cylinder.const 1 0) (X.act (Arrow.drop 1) a) = a := by
  rw [X.comp]
  exact (congrArg (fun u => X.act u a) Arrow.zero).trans (X.ident a)

theorem Simp.edges._proof_3 : @NeZero Nat (Zero.ofOfNat0) (1+1) := @Nat.instNeZeroSucc 1

theorem Simp.edges._proof_4 (X : Simp) (a : X.obj 0) :
    ∃ z : X.obj 1,
      X.act (Cylinder.const (@OfNat.ofNat (Fin 2) (nat_lit 0)
        (@Fin.instOfNat 2 Simp.edges._proof_3 (nat_lit 0))) 0) z = a ∧
      X.act (Cylinder.const (@OfNat.ofNat (Fin 2) (nat_lit 1)
        (@Fin.instOfNat 2 Simp.edges._proof_3 (nat_lit 1))) 0) z = a :=
  @Exists.intro (X.obj 1)
    (fun z => X.act (Cylinder.const 0 0) z = a ∧ X.act (Cylinder.const 1 0) z = a)
    (X.act (Arrow.drop 1) a)
    (@And.intro (X.act (Cylinder.const 0 0) (X.act (Arrow.drop 1) a) = a)
      (X.act (Cylinder.const 1 0) (X.act (Arrow.drop 1) a) = a)
      (Simp.edges._proof_1 X a) (Simp.edges._proof_2 X a))

attribute [local instance] Simp.edges._proof_3
def Simp.edges (X : Simp) : Components.Graph (X.obj 0) where
  edge a b := ∃ z : X.obj 1, X.act (Cylinder.const 0 0) z = a ∧ X.act (Cylinder.const 1 0) z = b
  deg := Simp.edges._proof_4 X
end
abbrev Simp.components (X : Simp) := Components.Pi X.edges
def Simp.cls (X : Simp) (x : X.obj 0) : X.components := Quotient.mk (classes X.edges) x
theorem Simp.same (X : Simp) (x : X.obj n) (i : Fin (n+1)) :
    X.cls (X.act (Arrow.pick i) x) = X.cls (X.act (Arrow.pick 0) x) := by
  symm
  exact Quotient.sound (Path.step (G := X.edges)
    ⟨X.act (Arrow.fromZero i) x,X.comp _ _ _,X.comp _ _ _⟩)
def Simp.quotient (X : Simp) : Map X (discrete X.components) where
  app x := X.cls (X.act (Arrow.pick 0) x)
  natural f x := (congrArg X.cls (X.comp (Arrow.pick 0) f x)).trans
    (X.same x ⟨f.first,Nat.lt_succ_of_le (f.bound _ _)⟩)
def Map.components (p : Map X Y) : X.components → Y.components :=
  Quotient.lift (fun x => Y.cls (p.app x)) fun _ _ g => Quotient.sound (Components.Path.map
    (G := X.edges) (H := Y.edges) p.app (by
      rintro _ _ ⟨z,rfl,rfl⟩
      exact ⟨p.app z,(p.natural _ _).symm,(p.natural _ _).symm⟩) g)
def Truncated (X : Simp) := TrivialFibration X.quotient
def Simp.constant (X : Simp) (x : X.obj 0) (n : Nat) : X.obj n := X.act (Arrow.drop n) x
theorem Simp.constant_natural (X : Simp) (x : X.obj 0) (u : Arrow m n) :
    X.act u (X.constant x n) = X.constant x m := X.comp u _ _
theorem Simp.constant_zero (X : Simp) (x : X.obj 0) : X.constant x 0 = x :=
  (congrArg (fun f => X.act f x) Arrow.zero).trans (X.ident x)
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
variable {X Y Z : Simp} {n : Nat}
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace PathObject
abbrev path (X : Simp) := functions (simplex 1) X
def ev (X : Simp) (i : Fin 2) : Map (path X) X where
  app t := t.app (const i _,Arrow.ident _)
  natural u t := t.natural u (const i _,Arrow.ident _)
end PathObject
namespace Fillers
def terminate (X : Simp) : Map X (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
def basepoint (x : X.obj 0) : Map (discrete Unit) X :=
  ⟨fun _ => X.constant x _,fun u _ => (X.constant_natural x u).symm⟩
end Fillers
end Pasting
end WeakUnits

/- The vertical lifting condition used to present injective fibrancy. -/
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
def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)

def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop :=
  ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) →
    (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b
def VerticalTest {X Y : Simp} (f : Map X Y) := Vertical.Anodyne f.range.asPart

def InjectiveFibrant (T : Pre C) : Prop := InjectiveFor VerticalTest T
end WeakUnits.Theta
namespace WeakUnits.Theta.Site
structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t
variable {C : Cat} {X Y K L : SetPre C}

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
theorem top (A : Part X) : Below A (full X) := fun _ _ => trivial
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
variable {Y₀ : Pasting.Simp} {V : Pasting.Sub Y₀}
def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C where
  obj x := Pasting.PartialMap V (T.obj x)
  res f s := s.post (T.act f)
  ident _ := Pasting.PartialMap.ext fun _ _ => T.ident _
  comp f g _ := Pasting.PartialMap.ext fun _ _ => T.comp f g _
open Pasting (Arrow Simp Map PartialMap Sub simplex)
variable {m n : Nat}
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩

def changeParameter (T : Pre C) (f : Arrow m n) :
    NatMap (power T (Pasting.full (simplex n))) (power T (Pasting.full (simplex m))) :=
  ⟨fun t => PartialMap.pull t (simplexMap f) (fun _ _ => trivial),fun _ _ => rfl⟩

def mapping (A : Part X) (T : Pre C) : Simp where
  obj n := Label A (power T (Pasting.full (simplex n)))
  act f t := t.post (changeParameter T f)
  ident _ := rfl
  comp _ _ _ := rfl

def restrictMap (T : Pre C) (h : Below A B) : Map (mapping B T) (mapping A T) :=
  ⟨fun t => Label.restr t h,fun _ _ => rfl⟩
namespace Label
theorem ext {a b : Label A K} (e : ∀ {x} (s : X.obj x) h, a.val s h = b.val s h) : a = b := by
  cases a
  cases b
  dsimp only at e
  cases funext fun x => funext fun s => funext (@e x s)
  rfl

theorem at_eq {a b : Label A K} (e : a = b) {x} (s : X.obj x) h :
    a.val s h = b.val s h := congrArg (fun t => t.val s h) e

theorem congr (a : Label A K) {x} {s t : X.obj x} (hs : A.has s) (ht : A.has t)
    (e : s = t) : a.val s hs = a.val t ht := by cases e; rfl
end Label
end WeakUnits.Theta.Site
namespace WeakUnits.Theta
open Site
variable {C : Cat} {X Y : Pre C} {K L : SetPre C} {x y : C.Obj} {m n : Nat}

def Pre.level (X : Pre C) (n : Nat) : SetPre C where
  obj x := (X.obj x).obj n
  res f := (X.act f).app
  ident := X.ident
  comp := X.comp

def Pre.operator (X : Pre C) (u : Pasting.Arrow m n) : NatMap (X.level n) (X.level m) :=
  ⟨fun {x} => (X.obj x).act u,fun f t => ((X.act f).natural u t).symm⟩
end WeakUnits.Theta
namespace WeakUnits.Theta.Site
open Pasting (Arrow Simp Map PartialMap Sub)
variable {C : Cat} {X K : SetPre C} {A B : Part X} {T R : Pre C}
    {P : Simp} {U V : Sub P} {z : C.Obj}

def space (A : Part X) (T : Pre C) : Simp where
  obj n := Label A (T.level n)
  act u p := Label.post p (T.operator u)
  ident _ := Label.ext fun _ _ => (T.obj _).ident _
  comp u v _ := Label.ext fun _ _ => (T.obj _).comp u v _

def select (T : Pre C) (h : Below A B) : Map (space B T) (space A T) :=
  ⟨fun p => Label.restr p h,fun _ _ => rfl⟩
end WeakUnits.Theta.Site
namespace WeakUnits.Theta.Descent
open Pasting
variable {m n : Nat}
def ordinalOp (a : Arrow m n) : Relative.Op m n where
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
open Cylinder (const)
variable {X Y Z K : Simp} {m n : Nat} {U : Sub K}
def Sub.space (V : Sub X) : Relative.Space where
  obj n := {t : X.obj n // V.has t}
  pull a t := ⟨_,V.stable (Arrow.fromOp a) t.property⟩
  unit t := Subtype.ext (X.ident t.val)
  comp a b t := Subtype.ext (X.comp (Arrow.fromOp a) (Arrow.fromOp b) t.val)
def Sub.toSimp (U : Sub K) := U.space.asSimp
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
namespace MappingPath
open PathObject
variable {f : Map X Y}

structure Datum (f : Map X Y) (n : Nat) where
  source : X.obj n
  line : (path Y).obj n
  eq : f.app source = (ev Y 0).app line

theorem Datum.ext {a b : Datum f n} (s : a.source = b.source) (l : a.line = b.line) :
    a = b := by cases a; cases b; cases s; cases l; rfl

def obj (f : Map X Y) : Simp where
  obj := Datum f
  act u t := ⟨X.act u t.source,(path Y).act u t.line,(f.natural u _).trans
    ((congrArg (Y.act u) t.eq).trans ((ev Y 0).natural u _).symm)⟩
  ident _ := Datum.ext (X.ident _) rfl
  comp u v _ := Datum.ext (X.comp u v _) rfl

def first (f : Map X Y) : Map (obj f) X := ⟨Datum.source,fun _ _ => rfl⟩
def route (f : Map X Y) : Map (obj f) (path Y) := ⟨Datum.line,fun _ _ => rfl⟩
def last (f : Map X Y) : Map (obj f) Y := (route f).thenMap (ev Y 1)
end MappingPath
namespace Fork
variable {f : Map X Z} {g : Map Y Z}

structure Pair (f : Map X Z) (g : Map Y Z) (n : Nat) where
  fst : X.obj n
  snd : Y.obj n
  meet : f.app fst = g.app snd

theorem Pair.ext {a b : Pair f g n} (l : a.fst = b.fst) (r : a.snd = b.snd) : a = b := by
  cases a
  cases b
  cases l
  cases r
  rfl

def obj (f : Map X Z) (g : Map Y Z) : Simp where
  obj := Pair f g
  act u t := ⟨X.act u t.fst,Y.act u t.snd,(f.natural u _).trans
    ((congrArg (Z.act u) t.meet).trans (g.natural u _).symm)⟩
  ident _ := Pair.ext (X.ident _) (Y.ident _)
  comp u v _ := Pair.ext (X.comp u v _) (Y.comp u v _)

def first (f : Map X Z) (g : Map Y Z) : Map (obj f g) X := ⟨Pair.fst,fun _ _ => rfl⟩
def last (f : Map X Z) (g : Map Y Z) : Map (obj f g) Y := ⟨Pair.snd,fun _ _ => rfl⟩
end Fork
namespace Track
section
set_option linter.auxLemma false

theorem ends._proof_1 : ∀ {k m : Nat} (f : Arrow k m) {x : (simplex 1).obj m},
    x = const 0 m ∨ x = const 1 m →
      (simplex 1).act f x = const 0 k ∨ (simplex 1).act f x = const 1 k := by
  rintro m n u t (rfl|rfl)
  · exact .inl rfl
  exact .inr rfl

theorem perimeter._proof_1 : @NeZero Nat (Zero.ofOfNat0) (1+1) := @Nat.instNeZeroSucc 1
attribute [local instance] perimeter._proof_1

def ends : Sub (simplex 1) where
  has t := t = const 0 _ ∨ t = const 1 _
  stable := @ends._proof_1
end
end Track
namespace Arc
open Track
def fibre (p : Map X Y) (y : Y.obj 0) : Sub X where
  has t := p.app t = Y.constant y _
  stable u t h := (p.natural u t).trans ((congrArg (Y.act u) h).trans (Y.constant_natural _ _))
def atEnd {X : Simp} (u : X.obj 1) (i : Fin 2) := X.act (const i 0) u
section
set_option linter.auxLemma false

theorem border._proof_1 (e : Fin 2 → X.obj 0) :
    ∀ {k m : Nat} (f : Arrow k m) (x : (simplex 1).obj m) (_h : ends.has x),
      X.constant (if Arrow.first ((simplex 1).act f x) = 0 then e 0 else e 1) k =
        X.act f (X.constant (if Arrow.first x = 0 then e 0 else e 1) m) := by
  rintro m n u t (rfl|rfl)
  · exact (X.constant_natural (e 0) u).symm
  exact (X.constant_natural (e 1) u).symm

theorem border._proof_2 : @NeZero Nat (Zero.ofOfNat0) (1+1) := @Nat.instNeZeroSucc 1
attribute [local instance] border._proof_2

def border (e : Fin 2 → X.obj 0) : PartialMap ends X where
  val t _ := X.constant (if Arrow.first t = 0 then e 0 else e 1) _
  natural := @border._proof_1 _ e
end
def across (u : X.obj 1) : PartialMap (full (simplex 1)) X :=
  ⟨fun t _ => X.act t u,fun g t _ => (X.comp g t _).symm⟩
end Arc
namespace Fillers
abbrev finish (x : X.obj 0) := MappingPath.last (basepoint x)

abbrev between (x y : X.obj 0) := (Arc.fibre (finish x) y).toSimp
def solutions (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) :
    Sub (functions K X) where
  has q := ∀ {m} (s : K.obj m) (v : Arrow m _),
    (∀ h, q.app (s,v) = l.val s h) ∧ p.app (q.app (s,v)) = r.val s trivial
  stable u _ h := fun s v => h s (v.comp u)

def space (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) :=
  (solutions p l r).toSimp
end Fillers
end WeakUnits.Pasting
namespace WeakUnits.Theta.Indexed
open Pasting Pasting.Arc
abbrev Extensions {X Y : Simp} (p : Map X Y) (e : Fin 2 → X.obj 0) (g : Y.obj 1) :=
  Pasting.Fillers.space p (border e) (across g)
end WeakUnits.Theta.Indexed
namespace WeakUnits.Bar.Diagram.Base
open Pasting Pasting.Fillers
def OneType (Z : Simp) := ∀ x y : Z.obj 0, Truncated (between x y)
end WeakUnits.Bar.Diagram.Base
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
variable {J K : Category.{0,0}} {m n : Nat}

structure String (J : Category.{0,0}) (n : Nat) where
  obj : ∀ i, i ≤ n → J.Obj
  hom : ∀ i j (a : i ≤ j) (b : j ≤ n), J.Hom (obj i (Nat.le_trans a b)) (obj j b)
  unit : ∀ i a, hom i i (Nat.le_refl _) a = J.one (obj _ a)
  comp : ∀ i j k (a : i ≤ j) (b : j ≤ k) (c : k ≤ n),
    J.mul (hom i j a (Nat.le_trans b c)) (hom j k b c) = hom i k (Nat.le_trans a b) c
namespace String
def const (v : J.Obj) (n) : String J n where
  obj _ _ := v
  hom _ _ _ _ := J.one v
  unit _ _ := rfl
  comp _ _ _ _ _ _ := J.left _

def res (p : String J n) (u : Arrow m n) : String J m where
  obj i h := p.obj _ (u.bound i h)
  hom i j a b := p.hom _ _ (u.mono i j _ _ a) (u.bound j b)
  unit i a := p.unit _ (u.bound i a)
  comp _ _ _ _ _ _ := p.comp _ _ _ _ _ _

def post (p : String J n) (F : Fun J K) : String K n where
  obj i h := F.obj (p.obj i h)
  hom i j a b := F.map (p.hom i j a b)
  unit i h := by rw [p.unit,F.one]
  comp _ _ _ _ _ _ := by rw [← F.mul,p.comp]
end String

def nerve (J : Category.{0,0}) : Simp where
  obj := String J
  act u p := p.res u
  ident _ := rfl
  comp _ _ _ := rfl

def induced (F : Fun J K) : Map (nerve J) (nerve K) :=
  ⟨fun p => p.post F,fun _ _ => rfl⟩
namespace String
variable (p : String J n)

def first := p.obj 0 (Nat.zero_le n)

def front (u : Arrow m n) : J.Hom p.first (p.res u).first :=
  p.hom 0 _ (Nat.zero_le _) (u.bound 0 (Nat.zero_le _))
end String
def fix (J : Category.{0,0}) (x : K.Obj) : Fun J K where
  obj _ := x
  map _ := K.one x
  one _ := rfl
  mul _ _ := (K.left _).symm
structure Contracts (J : Category.{0,0}) where
  point : J.Obj
  eq : Homotopic (identity (nerve J)) (induced (fix J point))
end WeakUnits.Bar
namespace WeakUnits.Obstruction

universe u
variable {V : Type} {E : V → V → Sort u} {x y z : V}

inductive Route (E : V → V → Sort u) (x : V) : V → Type u where
  | start : Route E x x
  | next {y z : V} : Route E x y → E y z → Route E x z
  | prev {y z : V} : Route E x y → E z y → Route E x z

def Connected (E : V → V → Sort u) (x : V) : Prop := ∀ y, Nonempty (Route E x y)
end WeakUnits.Obstruction
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C} {x y z : C.Obj}
structure Fresh (D : Part P) where
  src : C.Obj
  label : P.obj src
  out : ¬ D.has label

def index (D : Part P) : Category.{0,0} where
  Obj := Fresh D
  Hom i j := {f : C.hom i.src j.src // P.res f j.label = i.label}
  one _ := ⟨_,P.ident _⟩
  mul f g := ⟨_,(P.comp f.val g.val _).symm.trans
    ((congrArg (P.res f.val) g.property).trans f.property)⟩
  left f := Subtype.ext (C.left f.val)
  right f := Subtype.ext (C.right f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)
def cut (B : Part P) (s : P.obj y) : Part (yo y) where
  has f := B.has (P.res f s)
  stable f g h := (congrArg B.has (P.comp f g s)).mp (B.stable f h)

def adjoin (B : Part P) (s : P.obj y) : Part P where
  has t := B.has t ∨ ∃ f : C.hom _ y, P.res f s = t
  stable f _ h := h.imp (fun v => B.stable f v) (by
    rintro ⟨g,rfl⟩
    exact ⟨C.mul f g,(P.comp f g s).symm⟩)
def Atomic (B : Part P) (s : P.obj y) :=
  ∀ {x} (f : C.hom x y), ¬ B.has (P.res f s) → x = y ∧ HEq f (C.unit y)

structure Stage (B : Part P) where
  globe : Fresh B
  atomic : Atomic B globe.label
  leg : ∀ i : Fresh (adjoin B globe.label), C.hom globe.src i.src
  value : ∀ i, P.res (leg i) i.label = globe.label
  unique : ∀ (i) (f : C.hom globe.src i.src), P.res f i.label = globe.label → f = leg i
namespace Stage
variable (S : Stage B)

abbrev domain := adjoin B S.globe.label
abbrev punctured := index S.domain
end Stage
namespace Interval
variable (e : Fin 2 → (space (full P) T).obj 0) (g : (space B T).obj 1)
def ends (s : P.obj x) (j : Fin 2) : (T.obj x).obj 0 := (e j).val s trivial

def edge (s : P.obj x) : (space (cut B s) T).obj 1 where
  val _ r := g.val _ r
  natural f u r := (g.congr _ (B.stable f r) (P.comp f u s).symm).trans (g.natural f _ r)
end Interval
end WeakUnits.Theta.Attachment
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section

def operator {a b : SimplexCategory} (f : a ⟶ b) : Pasting.Arrow a.len b.len where
  atV i h := (f.toOrderHom ⟨i,Nat.lt_succ_of_le h⟩).val
  bound i h := Nat.le_of_lt_succ (f.toOrderHom ⟨i,Nat.lt_succ_of_le h⟩).isLt
  mono _ _ _ _ e := f.toOrderHom.monotone (show (_ : Fin (a.len + 1)) ≤ _ from e)
def diagram (X : Pasting.Simp) : SSet.{0} where
  obj a := X.obj a.unop.len
  map f := ↾fun x => X.act (operator f.unop) x
  map_id _ := by ext x; exact X.ident _
  map_comp f g := by ext x; exact (X.comp (operator g.unop) (operator f.unop) x).symm
variable {X Y Z : Pasting.Simp} {K L : SSet.{0}}

def arrow (f : Pasting.Map X Y) : diagram X ⟶ diagram Y where
  app _ := ↾fun x => f.app x
  naturality _ _ a := by ext x; exact f.natural (operator a.unop) x
abbrev space (X : Pasting.Simp) : TopCat.{0} := SSet.toTop.obj (diagram X)
abbrev realize (f : Pasting.Map X Y) : space X ⟶ space Y := SSet.toTop.map (arrow f)
end
end WeakUnits.Geometry
namespace WeakUnits.Geometry.PrincipalTest
open Theta Theta.Site Theta.Attachment
open Pasting (Simp Arrow Map functions)
open Pasting.Arc (atEnd border across)
noncomputable section
variable {C : Cat} {P : SetPre C} {B : Part P} {T : Pre C} {x : C.Obj}

/-- Restriction of a simplex at a shape to the specified part of its representable. -/
def boundary (T : Pre C) (A : Part (yo x)) : Map (T.obj x) (Site.space A T) :=
  ⟨fun t => ⟨fun f _ => (T.act f).app t,fun f g _ => (T.comp f g t).symm⟩,
    fun u t => Label.ext fun f _ => (T.act f).natural u t⟩

/-- Keep the two specified endpoint labels and the old path on every old face. -/
def localPaths (e : Fin 2 → (Site.space (full P) T).obj 0) (g : (Site.space B T).obj 1)
    (s : P.obj x) : Simp :=
  Pasting.Fillers.space (boundary T (cut B s))
    (U := Pasting.Track.ends)
    ⟨fun t h => ((border e).val t h).val s trivial,fun u t h =>
      Label.at_eq ((border e).natural u t h) s trivial⟩
    (across (Interval.edge g s))

/-- The point of the function space representing the map. -/
def name {D K : Simp} (m : Map D K) : (functions D K).obj 0 :=
  ⟨fun w => m.app w.1,fun v w => m.natural v w.1⟩

/-- The map taking a simplex to the corresponding constant family. -/
def constants (D K : Simp) : Map K (functions D K) :=
  ⟨fun t => ⟨fun w => K.act w.2 t,fun v w => (K.comp v w.2 t).symm⟩,
    fun u t => Pasting.Map.ext fun w => K.comp w.2 u t⟩

/-- Pull back the endpoint map of paths starting at m along the constant families. -/
abbrev relativeFibre {D K : Simp} (q : (functions D K).obj 0) :=
  Pasting.Fork.obj (Pasting.Fillers.finish q) (constants D K)
section
set_option linter.auxLemma false
theorem transport._proof_1 : @NeZero Nat (Zero.ofOfNat0) (1+1) := @Nat.instNeZeroSucc 1
attribute [local instance] transport._proof_1

/-- A lift of the boundary edge ending at the final cell transports it back
to the fibre F at time zero. K is a path space with both endpoints in F. -/
def transport {X Y : Simp} (p : Map X Y) (e : Fin 2 → X.obj 0) (w : Y.obj 1) (K : Simp) : Prop :=
  let F := (Pasting.Arc.fibre p (atEnd w 0)).toSimp
  (∃ r : (Pasting.PathObject.path X).obj 0,
    (∀ {n} (u : Arrow n 1) (v : Arrow n 0), p.app (r.app (u,v)) = Y.act u w) ∧
    (Pasting.PathObject.ev X 1).app r = e 1 ∧
    ∃ a b : F.obj 0, a.val = (Pasting.PathObject.ev X 0).app r ∧ b.val = e 0 ∧
      Nonempty (ContinuousMap.HomotopyEquiv (space K) (space (Pasting.Fillers.between a b)))) ∧
  (Bar.Diagram.Base.OneType F → Pasting.Truncated K) ∧
  ((∀ a b : F.obj 0, Bar.Diagram.Base.OneType (Pasting.Fillers.between a b)) →
    Bar.Diagram.Base.OneType K)

end

/-- The comparison with the pullback preserves the principal value simplex by simplex. -/
def equivalentOver (S : Stage B) (e : Fin 2 → (Site.space (full P) T).obj 0)
    (g : (Site.space B T).obj 1)
    (q : (functions (Bar.nerve S.punctured) (localPaths e g S.globe.label)).obj 0) : Prop :=
  let U := Indexed.Extensions (select T (top B)) e g
  ∃ i : Map U (relativeFibre q),
    (∃ a : ContinuousMap.HomotopyEquiv (space U) (space (relativeFibre q)),
      a.toFun = (realize i).hom) ∧
    ∀ {n k} (t : U.obj n) (u : Arrow k 1) (v : Arrow k n),
      (i.app t).snd.val.app (u,v) = (t.val.app (u,v)).val S.globe.label trivial

/-- Every simplex of the obstruction is the restriction of a local solution to
the principal section. For every ordinal operator the initial segment of the
string transports the reindexed local solution back to the first object. -/
def coherent (S : Stage B) (e : Fin 2 → (Site.space (full P) T).obj 0)
    (g : (Site.space B T).obj 1)
    (m : Map (Bar.nerve S.punctured) (localPaths e g S.globe.label)) : Prop :=
  ∃ c : ∀ {n} (p : Bar.String S.punctured n), (localPaths e g p.first.label).obj n,
    (∀ {k n} (v : Arrow k n) (p : Bar.String S.punctured n),
      ((localPaths e g p.first.label).act v (c p)).val =
        (c (p.res v)).val.thenMap (T.act (p.front v).val)) ∧
    (∀ {n} (p : Bar.String S.punctured n),
      (m.app p).val = (c p).val.thenMap (T.act (S.leg p.first)))

/-- The Segal test concerns only inert globes. No local solution, acyclicity,
coherent cone or comparison equivalence is part of the input. -/
theorem obstruction_space (R : Support C) (S : Stage B) (k : InjectiveFibrant T)
    (segal : ∀ z (A : Part (yo (C := C) z)),
      (∀ {x} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
          R.globe y ∧ R.inert b ∧ C.mul a b = f) →
      Pasting.TrivialFibration (restrictMap T (top A)))
    (proper : ∀ i : S.punctured.Obj, ¬ R.globe i.src ∧
      ∀ {x} (f : C.hom x i.src), B.has (P.res f i.label) ↔ ¬ R.active f)
    (e : Fin 2 → (Site.space (full P) T).obj 0) (g : (Site.space B T).obj 1)
    (h : ∀ j, (select T (top B)).app (e j) = atEnd g j) :
    let D := Bar.nerve S.punctured
    let U := Indexed.Extensions (select T (top B)) e g
    let K := localPaths e g S.globe.label
    let extendsPath := ∃ t : (Site.space (full P) T).obj 1,
      (∀ j, atEnd t j = e j) ∧ (select T (top B)).app t = g
    ∃ m : Map D K, coherent S e g m ∧
      (∀ m' : Map D K, coherent S e g m' → Pasting.Homotopic m m') ∧
      transport (boundary T (cut B S.globe.label)) (Interval.ends e S.globe.label)
        (Interval.edge g S.globe.label) K ∧
      equivalentOver S e g (name m) ∧
      (extendsPath ↔ ∃ z : K.obj 0, Pasting.Homotopic m
        ((Pasting.Fillers.terminate D).thenMap (Pasting.Fillers.basepoint z))) ∧
      (extendsPath → (realize m).hom.Nullhomotopic) ∧
      (Bar.Contracts S.punctured → extendsPath ∧ ContractibleSpace (space U)) ∧
      (∀ j : S.punctured.Obj, Obstruction.Connected S.punctured.Hom j →
        (Pasting.Truncated K → extendsPath ∧ ContractibleSpace (space U)) ∧
        (Bar.Diagram.Base.OneType K →
          (extendsPath ↔ (realize m).hom.Nullhomotopic) ∧
          (extendsPath ↔ ∀ x : space D, ∀ l : FundamentalGroup (space D) x,
            FundamentalGroup.map (realize m).hom x l = 1) ∧
          (extendsPath → ContractibleSpace (space U)))) := by
  sorry

/-- A substitution acts by restriction on the local paths of each proper piece.
No extension at the new principal cell is required. -/
theorem substitution_space (R : Support C) (S : Stage B) (k : InjectiveFibrant T)
    (segal : ∀ z (A : Part (yo (C := C) z)),
      (∀ {x} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
          R.globe y ∧ R.inert b ∧ C.mul a b = f) →
      Pasting.TrivialFibration (restrictMap T (top A)))
    (proper : ∀ i : S.punctured.Obj, ¬ R.globe i.src ∧
      ∀ {x} (f : C.hom x i.src), B.has (P.res f i.label) ↔ ¬ R.active f)
    (e : Fin 2 → (Site.space (full P) T).obj 0) (g : (Site.space B T).obj 1)
    (h : ∀ j, (select T (top B)).app (e j) = atEnd g j)
    {Q : SetPre C} {B' : Part Q} (H : Stage B')
    (u : Fin 2 → (Site.space (full Q) T).obj 0) (w : (Site.space B' T).obj 1)
    (F : Ordinary.Fun S.punctured H.punctured)
    (r : ∀ i : S.punctured.Obj, Map (localPaths u w (F.obj i).label) (localPaths e g i.label))
    (d : Map (localPaths u w H.globe.label) (localPaths e g S.globe.label))
    (faces : ∀ {n} {i j : S.punctured.Obj} (a : S.punctured.Hom i j)
      (b : (localPaths u w (F.obj i).label).obj n) (c : (localPaths u w (F.obj j).label).obj n),
      b.val = c.val.thenMap (T.act (F.map a).val) →
      ((r i).app b).val = ((r j).app c).val.thenMap (T.act a.val))
    (legs : ∀ {n} (i : S.punctured.Obj) (b : (localPaths u w H.globe.label).obj n)
      (c : (localPaths u w (F.obj i).label).obj n), b.val = c.val.thenMap (T.act (H.leg (F.obj i))) →
      (d.app b).val = ((r i).app c).val.thenMap (T.act (S.leg i)))
    (m : Map (Bar.nerve H.punctured) (localPaths u w H.globe.label)) (a : coherent H u w m) :
    let v := Bar.induced F
    let l := v.thenMap (m.thenMap d)
    let ext := ∃ t : (Site.space (full P) T).obj 1, (∀ j, atEnd t j = e j) ∧
      (select T (top B)).app t = g
    coherent S e g l ∧ (∀ z, coherent S e g z → ContinuousMap.Homotopic (realize z).hom (realize l).hom) ∧
    ∀ j : S.punctured.Obj, Obstruction.Connected S.punctured.Hom j →
      Bar.Diagram.Base.OneType (localPaths e g S.globe.label) →
      (ext ↔ ∀ x : space (Bar.nerve S.punctured), ∀ t : FundamentalGroup _ x,
        FundamentalGroup.map (realize l).hom x t = 1) ∧
      ((∀ x : space (Bar.nerve S.punctured), ∀ t : FundamentalGroup _ x,
        FundamentalGroup.map (realize v).hom x t = 1) →
        ext ∧ ContractibleSpace (space (Indexed.Extensions (select T (top B)) e g))) := by
  sorry

end
end WeakUnits.Geometry.PrincipalTest
