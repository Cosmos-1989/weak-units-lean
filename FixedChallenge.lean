module
public import Std

@[expose] public section

/-! # Fixed boundaries and top cells (Lemma 6.1)

The objects and maps of every site are given in wreath coordinates.
The universal property in FixedBy tests the pullback defining the
fixed-boundary presheaf against arbitrary simplicial presheaves.
The top-cell test uses the literal fibres of the two face maps.
-/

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
/-- Partial maps agree if they agree simplex by simplex. -/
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
/-- Restriction to a smaller subobject. -/
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
namespace Cylinder
/-- The constant simplex at endpoint i of the unit interval. -/
def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
end Cylinder
/-- Every square against the given inclusion has a diagonal filler. -/
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
/-- The right lifting property against all inclusions of simplicial subsets. -/
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
/-- The constant simplicial set on D. -/
def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl
open Components
/-- Equality of ordinal maps is determined by their vertex values. -/
theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
/-- The image of the initial vertex. -/
def Arrow.first {m n} (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
/-- The map selecting one vertex of an ordinal. -/
def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The unique ordinal map to [0]. -/
def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The edge from the initial vertex to the chosen vertex. -/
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
/-- Every vertex of a simplex lies in the component of the initial vertex. -/
theorem Simp.same (X : Simp) (x : X.obj n) (i : Fin (n+1)) :
    X.cls (X.act (Arrow.pick i) x) = X.cls (X.act (Arrow.pick 0) x) := by
  symm
  exact Quotient.sound (Path.step (G := X.edges)
    ⟨X.act (Arrow.fromZero i) x,X.comp _ _ _,X.comp _ _ _⟩)
/-- Send a simplex to its component in a discrete simplicial set. -/
def Simp.quotient (X : Simp) : Map X (discrete X.components) where
  app x := X.cls (X.act (Arrow.pick 0) x)
  natural f x := (congrArg X.cls (X.comp (Arrow.pick 0) f x)).trans
    (X.same x ⟨f.first,Nat.lt_succ_of_le (f.bound _ _)⟩)
/-- The induced function on connected components. -/
def Map.components (p : Map X Y) : X.components → Y.components :=
  Quotient.lift (fun x => Y.cls (p.app x)) fun _ _ g => Quotient.sound (Path.map
    (G := X.edges) (H := Y.edges) p.app (by
      rintro _ _ ⟨z,rfl,rfl⟩
      exact ⟨p.app z,(p.natural _ _).symm,(p.natural _ _).symm⟩) g)

/-- The image of the final vertex. -/
def Arrow.last (f : Arrow m n) := f.atV m (Nat.le_refl _)
/-- Postcompose a simplicial map. -/
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- The identity simplicial map. -/
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
/-- The constant n-simplex at a vertex. -/
def Simp.constant (X : Simp) (x : X.obj 0) (n : Nat) : X.obj n := X.act (Arrow.drop n) x

/-- Restriction preserves constant simplices. -/
theorem Simp.constant_natural (X : Simp) (x : X.obj 0) (u : Arrow m n) :
    X.act u (X.constant x n) = X.constant x m := X.comp u _ _

end WeakUnits.Pasting

namespace WeakUnits.CutMaps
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
end WeakUnits.CutMaps
namespace WeakUnits.Relative
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve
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
end WeakUnits.Relative
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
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
end WeakUnits.Join
namespace WeakUnits.Vertical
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
end WeakUnits.Vertical
namespace WeakUnits.Pasting
variable {k m n : Nat} {X Y : Simp}
/-- Write a monotone map as a simplicial operator on numbered vertices. -/
def Arrow.fromOp (a : Relative.Op m n) : Arrow m n where
  atV i hi := (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).val
  bound i hi := Nat.le_of_lt_succ (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).isLt
  mono _ _ _ _ h := a.mono h
/-- Present a simplicial set using monotone maps. -/
def Simp.asSpace (X : Simp) : Relative.Space where
  obj := X.obj
  pull a := X.act (Arrow.fromOp a)
  unit := X.ident
  comp a b t := X.comp (Arrow.fromOp a) (Arrow.fromOp b) t
/-- The corresponding subset in monotone coordinates. -/
def Sub.asPart (V : Sub X) : Relative.Terminal.Part X.asSpace where
  holds := V.has
  stable a _ h := V.stable (Arrow.fromOp a) h
/-- The simplicial image of a map. -/
def Map.range (f : Map X Y) : Sub Y where
  has t := ∃ s, f.app s = t
  stable := by
    rintro _ _ a _ ⟨s,rfl⟩
    exact ⟨_,f.natural a s⟩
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

/-- The sum of weights on the first n slots. -/
def sum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum w n + w n

/-- The size of the inner shape at a slot, extended by zero. -/
def weight (X : Shape C) (i : Nat) : Nat :=
  if h : i < X.len then S.size (X.slot ⟨i,h⟩) else 0

/-- Outer length plus the sizes of all inner shapes. -/
def size (X : Shape C) := X.len + sum (weight S X) X.len

end Support.Wreath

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

/-- A contravariant diagram of simplicial sets on the category of shapes. -/
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
/-- A natural transformation of simplicial presheaves. -/
structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)
/-- The identity transformation of a presheaf. -/
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
/-- Composition of presheaf maps. -/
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
/-- Test whether the inclusion of the simplicial image is anodyne. -/
def VerticalTest {X Y : Simp} (f : Map X Y) := Vertical.Anodyne f.range.asPart

/-- Right lifting against objectwise trivial monomorphisms, using the Kan test. -/
def InjectiveFibrant (T : Pre C) : Prop := InjectiveFor VerticalTest T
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
/-- A map of set-valued presheaves. -/
structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
/-- A family of sections closed under restriction. -/
structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)
/-- The entire presheaf as a subpresheaf. -/
def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩
/-- Inclusion of subpresheaves. -/
def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s
variable {A B D : Part X}
/-- A natural labelling on a specified subpresheaf. -/
structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s),
    val (X.res f s) (A.stable f h) = K.res f (val s h)
namespace Label
/-- Apply a natural map to each label. -/
def post (a : Label A K) (p : NatMap K L) : Label A L where
  val x h := p.app (a.val x h)
  natural f x h := by rw [a.natural,p.natural]
/-- Restrict a labelling to a smaller domain. -/
def restr (b : Label B K) (h : Below A B) : Label A K where
  val x e := b.val x (h x e)
  natural f x e := b.natural f _ (h x e)
end Label
/-- Restricting on the horizontal side gives the diagonal filler condition. -/
def Lifts (p : NatMap K L) (h : Below A B) : Prop :=
  ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b
variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}
/-- Maps from a fixed simplicial subset into each value of T. -/
def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C where
  obj x := Pasting.PartialMap V (T.obj x)
  res f s := s.post (T.act f)
  ident _ := Pasting.PartialMap.ext fun _ _ => T.ident _
  comp f g _ := Pasting.PartialMap.ext fun _ _ => T.comp f g _
/-- Restrict the simplicial parameter of a family. -/
def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) where
  app s := Pasting.PartialMap.restr s u
  natural _ _ := rfl
/-- The inclusion A ⊆ B induces a trivial fibration on maps into T. -/
def Exact (T : Pre C) (A B : Part X) : Prop :=
  ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h
/-- Existence and uniqueness of extensions to the larger subpresheaf. -/
structure UniqueOn (K : SetPre C) (A B : Part X) : Prop where
  inc : Below A B
  onto : ∀ p : Label A K, ∃ q : Label B K, q.restr inc = p
  one : ∀ p q : Label B K, p.restr inc = q.restr inc → p = q
end WeakUnits.Theta.Site

namespace WeakUnits.Theta
open Site
variable {C : Cat}
/-- The presheaf of connected components. -/
def Pre.pi (X : Pre C) : SetPre C where
  obj x := (X.obj x).components
  res f := (X.act f).components
  ident c := Quotient.inductionOn c fun _ => congrArg (X.obj _).cls (X.ident _)
  comp f g c := Quotient.inductionOn c fun _ => congrArg (X.obj _).cls (X.comp f g _)

/-- A functor between shape categories. -/
structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.hom x y → D.hom (obj x) (obj y)
  ident : ∀ x, map (C.unit x) = D.unit (obj x)
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z), map (C.mul f g) = D.mul (map f) (map g)

variable {C D : Cat}

namespace Fun
variable (F : Fun C D) {X Y Z : Shape C}

/-- Apply the inner functor to each slot, retaining the outer length. -/
def onShape (X : Shape C) : Shape D := ⟨X.len,fun i => F.obj (X.slot i)⟩

/-- Apply the functor to each inner component of a wreath map. -/
def onHom (f : Hom X Y) : Hom (F.onShape X) (F.onShape Y) :=
  ⟨f.outer, fun i j h => F.map (f.inner i j h)⟩
end Fun

namespace Site

/-- Restriction of a presheaf along the given functor. -/
def SetPre.pull (X : SetPre D) (F : Fun C D) : SetPre C where
  obj x := X.obj (F.obj x)
  res f := X.res (F.map f)
  ident s := by rw [F.ident,X.ident]
  comp f g s := by rw [F.comp,X.comp]

/-- A natural isomorphism of presheaves of sets. -/
structure SetIso (X Y : SetPre C) where
  to : NatMap X Y
  inv : NatMap Y X
  left : ∀ {x} (s : X.obj x), inv.app (to.app s) = s
  right : ∀ {x} (s : Y.obj x), to.app (inv.app s) = s

end Site

/-- Restrict a simplicial presheaf along a functor. -/
def Pre.pull (F : Pre D) (r : Fun C D) : Pre C where
  obj x := F.obj (r.obj x)
  act f := F.act (r.map f)
  ident := by
    intro x n t
    rw [r.ident]
    exact F.ident t
  comp := by
    intro x y z n f g t
    rw [r.comp]
    exact F.comp _ _ _
variable {X Y : Pre C}
/-- Restrict a transformation along the same functor. -/
def Transform.pull (f : Transform X Y) (i : Fun D C) : Transform (X.pull i) (Y.pull i) where
  val x := f.val (i.obj x)
  natural g := f.natural (i.map g)

/-- The presheaf of n-simplices. -/
def Pre.level (X : Pre C) (n : Nat) : SetPre C where
  obj x := (X.obj x).obj n
  res f := (X.act f).app
  ident := X.ident
  comp := X.comp
/-- A presheaf of sets as a diagram of discrete simplicial sets. -/
def Site.SetPre.const (K : SetPre C) : Pre C where
  obj x := ⟨fun _ => K.obj x,fun _ => id,fun _ => rfl,fun _ _ _ => rfl⟩
  act f := ⟨K.res f,fun _ _ => rfl⟩
  ident := K.ident
  comp := K.comp

namespace Support
variable (S : Support C) {x y z t : C.Obj}

/-- An active factorization is initial among factorizations through
inert maps. The mediating map is itself an embedded inclusion. -/
theorem least {a : C.hom x y} {b : C.hom y t} {f : C.hom x z} {g : C.hom z t}
    (ha : S.active a) (hb : S.inert b) (hg : S.inert g)
    (e : C.mul a b = C.mul f g) :
    ∃ d : C.hom y z, S.inert d ∧ C.mul a d = f ∧ C.mul d g = b ∧
      ∀ d' : C.hom y z, C.mul d' g = b → d' = d := by
  obtain ⟨d,ad,dg⟩ := S.lift ha hg e.symm
  exact ⟨d,S.inert_cancel hg (dg.symm ▸ hb),ad,dg,fun _ h => S.mono hg (h.trans dg.symm)⟩
/-- Chosen principal image of a section. -/
noncomputable def image (f : C.hom x z) : C.Obj := Classical.choose (S.factor f)
/-- The active map onto the support. -/
noncomputable def principal (f : C.hom x z) : C.hom x (S.image f) :=
  Classical.choose (Classical.choose_spec (S.factor f))
/-- The inert inclusion of the support. -/
noncomputable def embed (f : C.hom x z) : C.hom (S.image f) z :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (S.factor f)))

/-- The selected active and inert parts compose to the given arrow. -/
theorem spec (f : C.hom x z) :
    S.active (S.principal f) ∧ S.inert (S.embed f) ∧ C.mul (S.principal f) (S.embed f) = f :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (S.factor f)))
/-- Pullback of a section by any operator can only shrink its support. -/
theorem pre (a : C.hom x y) (b : C.hom y z) :
    ∃ d : C.hom (S.image (C.mul a b)) (S.image b),
      S.inert d ∧ C.mul d (S.embed b) = S.embed (C.mul a b) := by
  obtain ⟨u,v,e⟩ := S.spec (C.mul a b)
  obtain ⟨_,w,k⟩ := S.spec b
  obtain ⟨d,hd,_,eq,_⟩ := S.least u v w
    (e.trans ((C.assoc a (S.principal b) (S.embed b)).trans
      (congrArg (C.mul a) k)).symm)
  exact ⟨d,hd,eq⟩

/-- The subpresheaf of maps whose support is a globe. -/
noncomputable def core (z : C.Obj) : Part (yo (C := C) z) where
  has f := S.globe (S.image f)
  stable f g h := by
    obtain ⟨_,e,_⟩ := S.pre f g
    exact S.subglobe e h
/-- Restriction to each core is a trivial fibration on mapping spaces. -/
def Segal (T : Pre C) : Prop := ∀ z, Exact T (S.core z) (full _)

end Support

/-- Every labelling of a core extends uniquely. -/
def StrictSegal (S : Support C) (K : SetPre C) :=
  ∀ z, UniqueOn K (S.core z) (full _)
/-- Two cells agreeing on the whole boundary. -/
structure ParallelPair (S : Support C) (z : C.Obj) (K : SetPre C) where
  side : Bool → K.obj z
  agree : ∀ {x} (f : C.hom x z), ¬ S.active f →
    K.res f (side false) = K.res f (side true)

variable {K : Pre C} {F : Pre D}
/-- The universal property of the pullback of the two right Kan
extensions over a prescribed labelling of the lower site. -/
structure FixedBy (i : Fun D C) (a : Transform F (X.pull i))
    (p : Transform K X) (q : Transform (K.pull i) F) : Prop where
  square : p.pull i = q.thenMap a
  maps : ∀ {W : Pre C} (u : Transform W X) (v : Transform (W.pull i) F),
    u.pull i = v.thenMap a → ∃ t : Transform W K, t.thenMap p = u ∧
      (t.pull i).thenMap q = v ∧ ∀ l : Transform W K, l.thenMap p = u →
        (l.pull i).thenMap q = v → l = t

end WeakUnits.Theta

namespace WeakUnits.Theta.BoundaryTest
open Site Pasting
noncomputable section
variable {C D : Cat} {S : Support C} {T : Support D}
    {y : C.Obj} {z w : D.Obj}

/-- The fibre over two specified faces, in every simplicial degree. -/
def piece (d : GlobeFaces T z w) (X : Pre D) (c : Bool → (X.obj z).obj 0) : Simp where
  obj n := {t : (X.obj w).obj n // ∀ e, (X.act (d.face e)).app t = (X.obj z).constant (c e) n}
  act u t := ⟨(X.obj w).act u t.val,fun e => by
    rw [(X.act _).natural,t.property e]
    exact (X.obj _).constant_natural _ _⟩
  ident t := Subtype.ext ((X.obj _).ident t.val)
  comp u v t := Subtype.ext ((X.obj _).comp u v t.val)

/-- The map from every fixed-boundary fibre to its components is a trivial fibration. -/
def Zero (d : GlobeFaces T z w) (X : Pre D) : Prop :=
  ∀ p : ParallelPair T z (X.level 0), TrivialFibration (piece d X p.side).quotient

/-- Cells with the two specified faces after identification of the lower skeleton. -/
def Cells (i : Fun C D) (d : GlobeFaces T (i.obj y) w)
    {B : SetPre C} {A : SetPre D} (j : SetIso B (A.pull i)) (p : ParallelPair S y B) :=
  {c : A.obj w // ∀ e, A.res (d.face e) c = j.to.app (p.side e)}

/-- A coproduct of actual fibres before passing to components. -/
structure Strata (S : Support C) (i : Fun C D) (d : GlobeFaces T (i.obj y) w)
    {B : SetPre C} {X : Pre D} (a : Transform B.const (X.pull i)) {H : Pre D}
    (u : Transform H X) where
  endpoints : ParallelPair S y B → Bool → (X.obj (i.obj y)).obj 0
  faces : ∀ p e, endpoints p e = (a.val y).app (m := 0) (p.side e)
  insert : ∀ p, Map (piece d X (endpoints p)) (H.obj w)
  projects : ∀ p n (v : (piece d X (endpoints p)).obj n),
    (u.val w).app ((insert p).app v) = v.val
  sum : ∀ {L : Simp} (f : ∀ p, Map (piece d X (endpoints p)) L),
    ∃ g : Map (H.obj w) L, (∀ p, (insert p).thenMap g = f p) ∧
      ∀ h, (∀ p, (insert p).thenMap h = f p) → h = g

/-- The prescribed lower skeleton and the bijections from fixed-fibre components to cells with those faces. -/
structure Components (i : Fun C D) (d : GlobeFaces T (i.obj y) w)
    {B : SetPre C} {X : Pre D} (a : Transform B.const (X.pull i)) (H : Pre D)
    (s : Transform B.const (H.pull i)) (S : Support C) {u : Transform H X}
    (m : Strata S i d a u) : Prop where
  strict : StrictSegal T H.pi
  quotient : ∃ q : Transform H H.pi.const, ∀ x,
    q.val x = (H.obj x).quotient ∧ TrivialFibration (q.val x)
  cells : ∃ j : SetIso B (H.pi.pull i),
    (∀ x t, j.to.app (x := x) t = (H.obj (i.obj x)).cls ((s.val x).app (m := 0) t)) ∧
    ∀ p : ParallelPair S y B,
      ∃ b : (piece d X (m.endpoints p)).components → Cells i d j p,
        (∀ c, (b c).val = (m.insert p).components c) ∧
        Function.Injective b ∧ ∀ t, ∃ c, b c = t

/-- All labels and target spaces are quantified. The top fibre
condition appears only in the last implication. -/
def Realizes (S : Support C) (T : Support D) (i : Fun C D) (d : GlobeFaces T (i.obj y) w) : Prop :=
  ∀ (B : SetPre C) (X : Pre D) (a : Transform B.const (X.pull i)),
    ∃ (H : Pre D) (u : Transform H X)
      (r : Transform (H.pull i) B.const) (s : Transform B.const (H.pull i))
      (m : Strata S i d a u),
      FixedBy i a u r ∧ s.thenMap r = .id _ ∧ r.thenMap s = .id _ ∧
      s.thenMap (u.pull i) = a ∧
      (StrictSegal S B → InjectiveFibrant X → T.Segal X →
        T.Segal H ∧ (Zero d X → Components i d a H s S m))

/-- Lemma 6.1 on the tower of wreath sites. The comparison specifies
the inclusion on objects and arrows and the globes by suspension.
The pullback and the identification over the lower site are supplied
even before the Segal and truncation hypotheses are imposed. -/
theorem lemma_6_1 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))) (i : ∀ n, Fun (C n) (C (n+1)))
      (g : ∀ n, (C n).Obj)
      (d : ∀ n, GlobeFaces (S (n+1)) ((i n).obj (g n)) (g (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form ⟨0,fun _ => (C n).pt⟩) ∧
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n X, (S (n+1)).size ((w n).form X) = Support.Wreath.size (S n) X) ∧
      (i 0).obj (C 0).pt = (C 1).pt ∧
      (∀ n X, (i (n+1)).obj ((w n).form X) = (w (n+1)).form ((i n).onShape X)) ∧
      (∀ n {X Y} (f : (C (n+1)).hom ((w n).form X) ((w n).form Y)),
        ∃ u : (C (n+2)).hom ((w (n+1)).form ((i n).onShape X))
          ((w (n+1)).form ((i n).onShape Y)),
          HEq ((i (n+1)).map f) u ∧ (w (n+1)).read u = (i n).onHom ((w n).read f)) ∧
      g 0 = (C 0).pt ∧ (∀ n, g (n+1) = (w n).form ⟨1,fun _ => g n⟩) ∧
      ∀ n, Realizes (S n) (S (n+1)) (i n) (d n) := by sorry

end
end WeakUnits.Theta.BoundaryTest

namespace WeakUnits.Theta.BoundaryTest
open Site
noncomputable section
variable {C D : Cat} {i : Fun C D}
    {F G : Pre C} {X Y H K : Pre D}
    {a : Transform F (X.pull i)} {b : Transform G (Y.pull i)}
    {p : Transform H X} {q : Transform (H.pull i) F}
    {r : Transform K Y} {s : Transform (K.pull i) G}
/-- On a commuting square the projections determine the map of
pullbacks uniquely, and the quotient determines its strict image. -/
theorem natural (h : FixedBy i a p q) (k : FixedBy i b r s)
    (f : Transform F G) (g : Transform X Y) (e : a.thenMap (g.pull i) = f.thenMap b) :
    ∃ (u : Transform H K) (v : NatMap H.pi K.pi),
      u.thenMap r = p.thenMap g ∧ (u.pull i).thenMap s = q.thenMap f ∧
      (∀ x n (z : (H.obj x).obj n),
        v.app ((H.obj x).quotient.app z) = (K.obj x).quotient.app ((u.val x).app z)) ∧
      ∀ (t : Transform H K) (w : NatMap H.pi K.pi),
        t.thenMap r = p.thenMap g → (t.pull i).thenMap s = q.thenMap f →
        (∀ x n (z : (H.obj x).obj n),
          w.app ((H.obj x).quotient.app z) = (K.obj x).quotient.app ((t.val x).app z)) →
        t = u ∧ w = v := by sorry
end
end WeakUnits.Theta.BoundaryTest
