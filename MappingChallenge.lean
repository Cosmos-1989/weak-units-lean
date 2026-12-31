module
public import Std

@[expose] public section

/-! # Mapping classes on positive sites

Invert all objectwise weak equivalences of simplicial presheaves
on any wide subcategory. Compute the resulting sets of arrows
into injectively fibrant diagrams by simplicial mapping spaces. -/

namespace WeakUnits.Ordinary
universe u v w z

/-- A category with composition in execution order. -/
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)

/-- An identity and composition preserving map. -/
structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)

/-- A pair of mutually inverse arrows. -/
structure Iso (C : Category) (x y : C.Obj) where
  to : C.Hom x y
  inv : C.Hom y x
  unit : C.mul to inv = C.one x
  counit : C.mul inv to = C.one y

/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop

namespace Relative
variable (C : Relative.{u,v})

/-- Parenthesized words with specified endpoints. -/
inductive Word : C.Obj → C.Obj → Type (max u v)
  | arrow {a b} (f : C.Hom a b) : Word a b
  | undo {a b} (f : C.Hom a b) (w : C.weak f) : Word b a
  | join {a b c} (p : Word a b) (q : Word b c) : Word a c

/-- The congruence imposing the category equations and two inverse equations. -/
inductive Eqn : ∀ {a b}, C.Word a b → C.Word a b → Prop
  | same {a b} (p : C.Word a b) : Eqn p p
  | rev {a b} {p q : C.Word a b} : Eqn p q → Eqn q p
  | chain {a b} {p q r : C.Word a b} : Eqn p q → Eqn q r → Eqn p r
  | pair {a b c} {p q : C.Word a b} {r s : C.Word b c} :
    Eqn p q → Eqn r s → Eqn (.join p r) (.join q s)
  | assoc {a b c d} (p : C.Word a b) (q : C.Word b c) (r : C.Word c d) :
    Eqn (.join (.join p q) r) (.join p (.join q r))
  | left {a b} (p : C.Word a b) : Eqn (.join (.arrow (C.one a)) p) p
  | right {a b} (p : C.Word a b) : Eqn (.join p (.arrow (C.one b))) p
  | old {a b c} (f : C.Hom a b) (g : C.Hom b c) :
    Eqn (.join (.arrow f) (.arrow g)) (.arrow (C.mul f g))
  | unit {a b} (f : C.Hom a b) (w : C.weak f) :
    Eqn (.join (.arrow f) (.undo f w)) (.arrow (C.one a))
  | counit {a b} (f : C.Hom a b) (w : C.weak f) :
    Eqn (.join (.undo f w) (.arrow f)) (.arrow (C.one b))

/-- The word equivalence relation at fixed endpoints. -/
def equations (a b : C.Obj) : Setoid (C.Word a b) :=
  ⟨C.Eqn,⟨.same, .rev, .chain⟩⟩

/-- Ordinary localization with the same objects and equivalence classes of words. -/
def loc : Category where
  Obj := C.Obj
  Hom a b := Quotient (C.equations a b)
  one a := Quotient.mk _ (.arrow (C.one a))
  mul := Quotient.lift₂ (fun p q => Quotient.mk _ (.join p q))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.pair h k))
  left f := Quotient.inductionOn f fun p => Quotient.sound (Eqn.left p)
  right f := Quotient.inductionOn f fun p => Quotient.sound (Eqn.right p)
  assoc f g h := Quotient.inductionOn₃ f g h fun p q r => Quotient.sound (Eqn.assoc p q r)

/-- The functor sending an arrow to its one-letter word. -/
def embed : Fun C.toCategory C.loc where
  obj x := x
  map f := Quotient.mk (C.equations _ _) (.arrow f)
  one _ := rfl
  mul f g := Quotient.sound (Eqn.rev (Eqn.old f g))
end Relative
end WeakUnits.Ordinary

namespace WeakUnits.Components
universe u v w
/-- The existence of an edge is sufficient. Parallel edges may be forgotten. -/
structure Graph (A : Type u) where
  edge : A → A → Prop
  deg : ∀ a, edge a a
variable {A : Type u} {D : Type v}
/-- Unoriented reachability. -/
inductive Path (G : Graph A) : A → A → Prop
  | step {a b} : G.edge a b → Path G a b
  | rev {a b} : Path G a b → Path G b a
  | concat {a b c} : Path G a b → Path G b c → Path G a c
/-- The equivalence relation of connection by edge paths. -/
def classes (G : Graph A) : Setoid A :=
  ⟨Path G,fun a => .step (G.deg a),.rev,.concat⟩
/-- Connected components of a graph. -/
abbrev Pi (G : Graph A) := Quotient (classes G)
/-- An edge-preserving map carries paths to paths. -/
theorem Path.map {G : Graph A} {H : Graph D} {a b}
    (f : A → D) (h : ∀ a b, G.edge a b → H.edge (f a) (f b))
    (p : Path G a b) : Path H (f a) (f b) := by
  induction p with
  | step e => exact .step (h _ _ e)
  | rev _ ih => exact .rev ih
  | concat _ _ ih jh => exact .concat ih jh
end WeakUnits.Components

namespace WeakUnits
namespace Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/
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
end Arrow
/-- A simplicial set in ordinal coordinates. -/
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
/-- A simplicial map. -/
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
/-- A collection of simplices closed under all simplicial operators. -/
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
/-- Inclusion of simplicial subsets. -/
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- A simplicial map defined on a specified subset. -/
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
/-- Restrict to the smaller simplicial subset. -/
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- Postcompose a simplicial map. -/
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- The representable simplicial set Δ[n]. -/
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
/-- The identity simplicial map. -/
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
/-- A constant simplex of the interval. -/
def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
open Cylinder (const)
/-- A simplicial homotopy from a to b parametrized by Δ[1]. -/
structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
/-- The equivalence relation generated by simplicial homotopies. -/
inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
/-- Existence of a two-sided inverse up to chains of homotopies. -/
def HEquiv (a : Map X Y) := ∃ g : Map Y X,
  Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
end Pasting
namespace CutMaps
/-- A preorder regarded as a thin category. -/
structure Thin where
  Obj : Type
  le : Obj → Obj → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
/-- An order-preserving map between preorders. -/
structure Map (X Y : Thin) where
  app : X.Obj → Y.Obj
  mono : ∀ {x y}, X.le x y → Y.le (app x) (app y)
variable {X Y Z : Thin}
/-- The constant monotone map. -/
def constant (X : Thin) {Y : Thin} (y : Y.Obj) : Map X Y :=
  ⟨fun _ => y, fun _ => Y.refl y⟩
/-- Compose monotone maps. -/
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩
namespace Nerve
/-- The ordinal [n] as a thin category. -/
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans
/-- The two-element order false ≤ true. -/
def interval : Thin where
  Obj := Bool
  le i j := i = true → j = true
  refl _ := id
  trans a b := fun e => b (a e)
/-- A weakly increasing string of n + 1 elements of X. -/
abbrev Simplex (X : Thin) (n : Nat) := Map (ordinal n) X
end Nerve
end CutMaps
namespace Relative
open CutMaps CutMaps.Nerve
/-- A monotone map between two finite ordinals. -/
abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)
/-- The identity monotone map of the ordinal. -/
def ident (n) : Op n n := ⟨id,fun h => h⟩
/-- A simplicial set using monotone maps as operators. -/
structure Space where
  obj : Nat → Type
  pull : ∀ {k n}, Op k n → obj n → obj k
  unit : ∀ {n} (z : obj n), pull (ident n) z = z
  comp : ∀ {j k n} (a : Op j k) (b : Op k n) (z : obj n),
    pull a (pull b z) = pull (thenMap a b) z
namespace Terminal
/-- A simplicial subset. -/
structure Part (X : Space) where
  holds : ∀ {k}, X.obj k → Prop
  stable : ∀ {m k} (a : Op m k) (x : X.obj k), holds x → holds (X.pull a x)
/-- The constant simplex at one end of the interval. -/
def endpoint (k : Nat) (b : Bool) : Simplex interval k := constant _ (Y := interval) b
end Terminal
end Relative
namespace Join
open CutMaps CutMaps.Nerve Relative
open Relative.Terminal
/-- The Kan test by extending homotopies relative to a subset and one endpoint. -/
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
/-- A simplicial map defined on the given subobject. -/
structure Partial (A : Part X) (K : Space) where
  val : ∀ {n} (x : X.obj n), A.holds x → K.obj n
  nat : ∀ {m n} (u : Op m n) (x : X.obj n) (h : A.holds x),
    K.pull u (val x h) = val (X.pull u x) (A.stable u _ h)
/-- All partial maps to K extend to the ambient simplicial set. -/
def Extends (A : Part X) (K : Space) :=
  ∀ p : Partial A K, ∃ f : ∀ {n}, X.obj n → K.obj n,
    (∀ {m n} (u : Op m n) (x : X.obj n), K.pull u (f x) = f (X.pull u x)) ∧
    (∀ {n} (x : X.obj n) (h : A.holds x), f x = p.val x h)
/-- The cartesian product of simplicial sets. -/
def product (X Z : Space) : Space where
  obj n := X.obj n × Z.obj n
  pull u t := (X.pull u t.1,Z.pull u t.2)
  unit t := Prod.ext (X.unit t.1) (Z.unit t.2)
  comp u v t := Prod.ext (X.comp u v t.1) (Z.comp u v t.2)
/-- The union of the two faces A × Z and X × W in the product. -/
def box (A : Part X) (W : Part Z) : Part (product X Z) where
  holds t := A.holds t.1 ∨ W.holds t.2
  stable u _ h := h.imp (A.stable u _) (W.stable u _)
/-- The extension test into Kan spaces after taking the box with any inclusion. -/
def Anodyne (A : Part X) : Prop :=
  ∀ {K Z : Space} {W : Part Z}, Join.Kan K → Extends (box A W) K
end Vertical
namespace Pasting
variable {k m n : Nat} {X Y : Simp}
/-- Write a monotone map as a simplicial operator on numbered vertices. -/
def Arrow.fromOp (a : Relative.Op m n) : Arrow m n where
  atV i hi := (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).val
  bound i hi := Nat.le_of_lt_succ (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).isLt
  mono _ _ _ _ h := a.mono h
/-- The simplicial set of simplices belonging to V. -/
def Sub.space (V : Sub X) : Relative.Space where
  obj n := {t : X.obj n // V.has t}
  pull a t := ⟨_,V.stable (Arrow.fromOp a) t.property⟩
  unit t := Subtype.ext (X.ident t.val)
  comp a b t := Subtype.ext (X.comp (Arrow.fromOp a) (Arrow.fromOp b) t.val)
/-- Pull back the predicate defining U to the simplices of V. -/
def inside (U V : Sub X) : Relative.Terminal.Part V.space where
  holds x := U.has x.val
  stable u _ k := U.stable (Arrow.fromOp u) k
/-- Maps into Y extend across anodyne inclusions. -/
def KanObject (Y : Simp) : Prop :=
  ∀ {X : Simp} {U V : Sub X} (i : Below U V), Vertical.Anodyne (inside U V) →
    ∀ a : PartialMap U Y, ∃ b : PartialMap V Y, b.restr i = a
end Pasting

namespace Theta.Site
open Pasting (Arrow Map simplex)
variable {m n : Nat}
/-- The simplicial map of standard simplices induced by an ordinal map. -/
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩
end Theta.Site

namespace Theta
open Pasting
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
/-- Cartesian product of simplicial sets. -/
def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
end Theta

namespace Pasting
open Theta (times)
variable {X Y A B : Simp}
/-- The simplicial mapping space with n-simplices the maps out of X × Δ[n]. -/
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl

namespace Functions

/-- Precompose by a and postcompose by b on mapping spaces. -/
def change (a : Map X Y) (b : Map A B) : Map (functions Y A) (functions X B) where
  app t :=
    { app := fun x => b.app (t.app (a.app x.1,x.2))
      natural := fun u x =>
        (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl

/-- Restriction of a mapping space along the domain map. -/
def pre (a : Map X Y) (A) := change a (identity A)
end Functions
/-- Equivalence of the spaces of maps into every Kan object. -/
def KanTest (f : Map X Y) : Prop := ∀ {K}, KanObject K → HEquiv (Functions.pre f K)
end Pasting

namespace Pasting
open Components
variable {X Y : Simp}
/-- The map selecting one vertex of an ordinal. -/
def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The unique ordinal map to [0]. -/
def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- Selecting the sole vertex of [0] is the identity. -/
theorem Arrow.zero : pick (0 : Fin 1) = ident 0 :=
  Arrow.ext fun _ h => (Nat.eq_zero_of_le_zero h).symm
/-- The reflexive graph on vertices given by one-simplices. -/
def Simp.edges (X : Simp) : Components.Graph (X.obj 0) where
  edge a b := ∃ z : X.obj 1, X.act (Cylinder.const 0 0) z = a ∧ X.act (Cylinder.const 1 0) z = b
  deg a := ⟨X.act (Arrow.drop 1) a, by
    rw [X.comp]; exact (congrArg (fun u => X.act u a) Arrow.zero).trans (X.ident a), by
    rw [X.comp]; exact (congrArg (fun u => X.act u a) Arrow.zero).trans (X.ident a)⟩
/-- Components of the graph of vertices and edges. -/
abbrev Simp.components (X : Simp) := Components.Pi X.edges
/-- The component containing a vertex. -/
def Simp.cls (X : Simp) (x : X.obj 0) : X.components := Quotient.mk (classes X.edges) x
/-- The induced function on connected components. -/
def Map.components (p : Map X Y) : X.components → Y.components :=
  Quotient.lift (fun x => Y.cls (p.app x)) fun _ _ g => Quotient.sound (Path.map
    (G := X.edges) (H := Y.edges) p.app (by
      rintro _ _ ⟨z,rfl,rfl⟩
      exact ⟨p.app z,(p.natural _ _).symm,(p.natural _ _).symm⟩) g)
end Pasting

namespace Theta.Positive
open Site Pasting
variable {C : Cat} {K L : Simp}

/-- A subcategory with the same objects, specified by its allowed arrows. -/
structure Wide (C : Cat) where
  has : ∀ {x y}, C.hom x y → Prop
  unit : ∀ x, has (C.unit x)
  comp : ∀ {x y z} {f : C.hom x y} {g : C.hom y z}, has f → has g → has (C.mul f g)
/-- A simplicial presheaf on the indicated wide subcategory. -/
structure Space (W : Wide C) where
  obj : C.Obj → Simp
  act : ∀ {x y} (f : C.hom x y), W.has f → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x) (W.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (u : W.has f) (v : W.has g)
    (t : (obj z).obj n), (act f u).app ((act g v).app t) = (act (C.mul f g) (W.comp u v)).app t

variable {W : Wide C}
/-- A natural transformation on the wide subcategory. -/
structure Mor (P Q : Space W) where
  val : ∀ x, Map (P.obj x) (Q.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (h : W.has f) (t : (P.obj y).obj n),
    (val x).app ((P.act f h).app t) = (Q.act f h).app ((val y).app t)

variable {P Q R : Space W}

/-- Compose two natural transformations. -/
def Mor.seq (a : Mor P Q) (b : Mor Q R) : Mor P R where
  val x := (a.val x).thenMap (b.val x)
  natural f h t := by simp only [Pasting.Map.thenMap,a.natural,b.natural]

/-- Pointwise product with K on the wide subcategory. -/
def Space.tensor (P : Space W) (K : Simp) : Space W where
  obj x := times (P.obj x) K
  act f h := ⟨fun t => ((P.act f h).app t.1,t.2),
    fun u t => Prod.ext ((P.act f h).natural u t.1) rfl⟩
  ident t := Prod.ext (P.ident t.1) rfl
  comp f g h l t := Prod.ext (P.comp f g h l t.1) rfl
/-- Change the simplicial parameter of a diagram on the wide subcategory. -/
def Space.vary (P : Space W) (a : Map K L) : Mor (P.tensor K) (P.tensor L) where
  val _ := ⟨fun t => (t.1,a.app t.2),fun u t => Prod.ext rfl (a.natural u t.2)⟩
  natural _ _ _ := rfl
/-- Act by a transformation and leave the parameter unchanged. -/
def Mor.tensor (a : Mor P Q) (K : Simp) : Mor (P.tensor K) (Q.tensor K) where
  val x := ⟨fun t => ((a.val x).app t.1,t.2),fun u t => Prod.ext ((a.val x).natural u t.1) rfl⟩
  natural f h t := Prod.ext (a.natural f h t.1) rfl
/-- The simplicial space of natural transformations on the wide subcategory. -/
def Space.maps (P Q : Space W) : Simp where
  obj n := Mor (P.tensor (Pasting.simplex n)) Q
  act u t := (P.vary (simplexMap u)).seq t
  ident _ := rfl
  comp _ _ _ := rfl
/-- Precomposition on simplicial mapping spaces. -/
def Mor.into (a : Mor P Q) (R : Space W) : Map (Q.maps R) (P.maps R) :=
  ⟨fun t => (a.tensor _).seq t,fun _ _ => rfl⟩

/-- The identity on a diagram over the selected arrows. -/
def Space.id (P : Space W) : Mor P P := ⟨fun _ => Pasting.identity _,fun _ _ _ => rfl⟩

/-- Postcompose a family of maps. -/
def Mor.out (b : Mor Q R) (P : Space W) : Map (P.maps Q) (P.maps R) :=
  ⟨fun f => f.seq b,fun _ _ => rfl⟩

/-- A natural transformation as a vertex of the mapping space. -/
def Mor.plain (a : Mor P Q) : (P.maps Q).obj 0 where
  val x := ⟨fun t => (a.val x).app t.1,fun u t => (a.val x).natural u t.1⟩
  natural f h t := a.natural f h t.1

end Theta.Positive
end WeakUnits

namespace WeakUnits.Theta.Positive.Derived
open Site
open Ordinary (Relative)
open Pasting (HEquiv KanTest)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q R : Space W}

/-- All diagrams on the wide subcategory. The weak arrows are
objectwise Kan–Quillen weak equivalences, even on non-Kan inputs. -/
def all (W : Wide C) : Relative.{1,0} where
  Obj := Space W
  Hom := Mor
  one := Space.id
  mul := Mor.seq
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ i, KanTest (f.val i)

/-- Injectivity against the objectwise weak monomorphisms. -/
def Injective (R : Space W) : Prop :=
  ∀ {A B : Space W} (u : Mor A B), (∀ t n, Function.Injective (@(u.val t).app n)) →
    (∀ t, KanTest (u.val t)) → ∀ f : Mor A R, ∃ g : Mor B R, u.seq g = f

/-- The ordinary localization is computed by actual positive maps.
A single bivariant family computes all hom sets with injective target. -/
theorem localized_maps (W : Wide C) :
    ∃ D : ∀ (P R : Space W), Injective R → (P.maps R).components → (all W).loc.Hom P R,
      (∀ P R h, Function.Injective (D P R h) ∧ Function.Surjective (D P R h)) ∧
      (∀ {P R} h (f : Mor P R), D P R h ((P.maps R).cls f.plain) = (all W).embed.map f) ∧
      (∀ {P Q R} h (f : Mor P Q) (z : (Q.maps R).components),
        D P R h ((f.into R).components z) = (all W).loc.mul ((all W).embed.map f) (D Q R h z)) ∧
      (∀ {P Q R} h k (g : Mor Q R) (z : (P.maps Q).components),
        D P R h ((g.out P).components z) = (all W).loc.mul (D P Q k z) ((all W).embed.map g)) ∧
      ∀ (P R : Space W), Injective R →
        (Nonempty (Ordinary.Iso (all W).loc P R) ↔ ∃ f : Mor P R, ∀ t, KanTest (f.val t)) := by sorry

end
end WeakUnits.Theta.Positive.Derived

namespace WeakUnits.Ordinary.Relative
universe u v
variable (C : Relative.{u,v})
/-- A weak arrow gives an isomorphism in the localization with formal inverse. -/
def invert {x y} (f : C.Hom x y) (w : C.weak f) : Iso C.loc x y where
  to := C.embed.map f
  inv := Quotient.mk (C.equations _ _) (.undo f w)
  unit := Quotient.sound (Eqn.unit f w)
  counit := Quotient.sound (Eqn.counit f w)
end WeakUnits.Ordinary.Relative

namespace WeakUnits.Ordinary.Relative
universe u v
variable {C : Relative.{u,v}} {A B D E : C.Obj}
    {P : ∀ {a b : C.Obj}, C.Hom a b → Prop}

/-- A single span representing a prescribed arrow of a localization. -/
def Roof (C : Relative.{u,v}) (P : ∀ {a b : C.Obj}, C.Hom a b → Prop)
    {a b : C.Obj} (z : C.loc.Hom a b) : Prop :=
  ∃ d : C.Obj, ∃ (u : C.Hom d a) (v : C.Hom d b), P u ∧ C.loc.mul (C.embed.map u) z = C.embed.map v

/-- The last field concerns only formal inverses, never arbitrary words. -/
structure Denominators (C : Relative.{u,v}) (P : ∀ {a b : C.Obj}, C.Hom a b → Prop) : Prop where
  ident : ∀ a, P (C.one a)
  comp : ∀ {a b c} {u : C.Hom a b} {v : C.Hom b c}, P u → P v → P (C.mul u v)
  square : ∀ {a b c} (u : C.Hom a c) (v : C.Hom b c), P v →
    ∃ d, ∃ (s : C.Hom d a) (t : C.Hom d b), P s ∧ C.mul s u = C.mul t v
  undo : ∀ {a b} (u : C.Hom a b) (w : C.weak u), Roof C P (C.invert u w).inv

namespace Denominators
variable (h : Denominators C P)
include h
/-- The fraction rules represent each localized morphism by a roof. -/
theorem roof (z : C.loc.Hom A B) : Roof C P z := by sorry
end Denominators
end WeakUnits.Ordinary.Relative
