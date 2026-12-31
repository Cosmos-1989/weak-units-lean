module
public import Std

@[expose] public section

/-! # Transport of labelled cells over a fixed boundary path

A covering family of labels meets every connected component of the
specified strict fibre. A separating family meets each component at
most once, counting labels with their indices.
-/
namespace WeakUnits.Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
/-- The identity on a finite ordinal. -/ def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
/-- The composite of two ordinal maps. -/ def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
end Arrow
/-- A simplicial set in ordinal coordinates. -/ structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
/-- A simplicial map. -/ structure Map (X Y : Simp) where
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
/-- Postcompose a partial map without changing its domain. -/
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
/-- Restrict to the smaller simplicial subset. -/
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- Every square against the given inclusion has a diagonal filler. -/
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
/-- A constant simplex of the interval. -/ def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
open Cylinder (const)
end WeakUnits.Pasting
namespace WeakUnits.CutMaps
/-- A preorder regarded as a thin category. -/ structure Thin where
  Obj : Type
  le : Obj → Obj → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
/-- An order-preserving map between preorders. -/ structure Map (X Y : Thin) where
  app : X.Obj → Y.Obj
  mono : ∀ {x y}, X.le x y → Y.le (app x) (app y)
variable {X Y Z : Thin}
/-- The constant monotone map. -/ def constant (X : Thin) {Y : Thin} (y : Y.Obj) : Map X Y :=
  ⟨fun _ => y, fun _ => Y.refl y⟩
/-- Compose monotone maps. -/ def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩
namespace Nerve
/-- The ordinal [n] as a thin category. -/ def ordinal (n : Nat) : Thin where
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
/-- A weakly increasing string of n + 1 elements of X. -/
abbrev Simplex (X : Thin) (n : Nat) := Map (ordinal n) X
end Nerve
end WeakUnits.CutMaps
namespace WeakUnits.Relative
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve
/-- A monotone map between two finite ordinals. -/ abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)
/-- The identity monotone map of the ordinal. -/ def ident (n) : Op n n := ⟨id,fun h => h⟩
/-- A simplicial set using monotone maps as operators. -/ structure Space where
  obj : Nat → Type
  pull : ∀ {k n}, Op k n → obj n → obj k
  unit : ∀ {n} (z : obj n), pull (ident n) z = z
  comp : ∀ {j k n} (a : Op j k) (b : Op k n) (z : obj n),
    pull a (pull b z) = pull (thenMap a b) z
namespace Terminal
/-- A simplicial subset. -/ structure Part (X : Space) where
  holds : ∀ {k}, X.obj k → Prop
  stable : ∀ {m k} (a : Op m k) (x : X.obj k), holds x → holds (X.pull a x)
/-- The constant simplex at one end of the interval. -/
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
/-- A simplicial map defined on the given subobject. -/
structure Partial (A : Part X) (K : Space) where
  val : ∀ {n} (x : X.obj n), A.holds x → K.obj n
  nat : ∀ {m n} (u : Op m n) (x : X.obj n) (h : A.holds x),
    K.pull u (val x h) = val (X.pull u x) (A.stable u _ h)
/-- All partial maps to K extend to the ambient simplicial set. -/ def Extends (A : Part X) (K : Space) :=
  ∀ p : Partial A K, ∃ f : ∀ {n}, X.obj n → K.obj n,
    (∀ {m n} (u : Op m n) (x : X.obj n), K.pull u (f x) = f (X.pull u x)) ∧
    (∀ {n} (x : X.obj n) (h : A.holds x), f x = p.val x h)
/-- The cartesian product of simplicial sets. -/ def product (X Z : Space) : Space where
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
/-- The simplicial set of simplices belonging to V. -/ def Sub.space (V : Sub X) : Relative.Space where
  obj n := {t : X.obj n // V.has t}
  pull a t := ⟨_,V.stable (Arrow.fromOp a) t.property⟩
  unit t := Subtype.ext (X.ident t.val)
  comp a b t := Subtype.ext (X.comp (Arrow.fromOp a) (Arrow.fromOp b) t.val)
variable {X Y Z : Simp}
/-- Pull back the predicate defining U to the simplices of V. -/
def inside (U V : Sub X) : Relative.Terminal.Part V.space where
  holds x := U.has x.val
  stable u _ k := U.stable (Arrow.fromOp u) k
/-- The right lifting property against all anodyne inclusions. -/ def KanFibration (p : Map Y Z) : Prop :=
  ∀ {X : Simp} {U V : Sub X} (i : Below U V), Vertical.Anodyne (inside U V) → Lifts p i
end WeakUnits.Pasting
namespace WeakUnits.Components
universe u
/-- A directed graph with a loop at each vertex. -/
structure Graph (A : Type u) where
  edge : A → A → Prop
  deg : ∀ a, edge a a
variable {A : Type u}
/-- The equivalence relation generated by graph edges. -/
inductive Path (G : Graph A) : A → A → Prop
  | step {a b} : G.edge a b → Path G a b
  | rev {a b} : Path G a b → Path G b a
  | concat {a b c} : Path G a b → Path G b c → Path G a c
end WeakUnits.Components
namespace WeakUnits.Pasting
variable {X Y : Simp}
/-- The unique ordinal map to [0]. -/ def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The constant n-simplex at a vertex. -/
def Simp.constant (X : Simp) (x : X.obj 0) (n : Nat) : X.obj n := X.act (Arrow.drop n) x
/-- Equality of ordinal maps is determined by their vertex values. -/
theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
/-- The map selecting one vertex of an ordinal. -/ def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- Selecting the sole vertex of [0] is the identity. -/
theorem Arrow.zero : pick (0 : Fin 1) = ident 0 :=
  Arrow.ext fun _ h => (Nat.eq_zero_of_le_zero h).symm
/-- All restrictions of a constant simplex are constant. -/
theorem Simp.constant_natural {m n} (X : Simp) (x : X.obj 0) (u : Arrow m n) :
    X.act u (X.constant x n) = X.constant x m := X.comp u _ _
/-- The constant zero-simplex of a vertex is the vertex itself. -/
theorem Simp.constant_zero (X : Simp) (x : X.obj 0) : X.constant x 0 = x :=
  (congrArg (fun f => X.act f x) Arrow.zero).trans (X.ident x)
namespace Arc
/-- Evaluate an edge at one endpoint. -/
def atEnd {X : Simp} (u : X.obj 1) (i : Fin 2) := X.act (Cylinder.const i 0) u
/-- The two endpoints of a constant edge agree with the chosen vertex. -/
theorem constant (a : X.obj 0) (i) : atEnd (X.constant a 1) i = a :=
  (X.constant_natural _ _).trans (X.constant_zero _)
/-- The edge projects to a constant edge. -/
def Still (p : Map X Y) (u : X.obj 1) := ∃ z, p.app u = Y.constant z 1
/-- The graph whose edges project to constant edges. -/
def graph (p : Map X Y) : Components.Graph (X.obj 0) where
  edge a b := ∃ u, atEnd u 0 = a ∧ atEnd u 1 = b ∧ Still p u
  deg a := ⟨X.constant a 1,constant _ _,constant _ _,_,p.natural _ _⟩
/-- Connection by a zigzag in one fibre. -/ def Rel (p : Map X Y) := Components.Path (graph p)
variable {p : Map X Y} {a b : X.obj 0} {u : X.obj 1} {w : Y.obj 1} {A B : Type}

/-- Adjust both endpoints within their fibre components while preserving the projected edge. -/
theorem adjust (k : KanFibration p)
    (l : Rel p (atEnd u 0) a) (r : Rel p (atEnd u 1) b) :
    ∃ v : X.obj 1, atEnd v 0 = a ∧ atEnd v 1 = b ∧ p.app v = p.app u := by sorry

/-- Each component over the specified face contains the label of some cell.
The labels need not exhaust all vertices. -/
structure Covers (p : Map X Y) (z : Y.obj 0) (f : A → X.obj 0) : Prop where
  over : ∀ x, p.app (f x) = z
  onto : ∀ t, p.app t = z → ∃ x, Rel p t (f x)

/-- Different labels represent different fibre components. -/
def Separates (p : Map X Y) (f : A → X.obj 0) :=
  ∀ x y, Rel p (f x) (f y) → x = y

/-- An edge joining the given vertices projects to w. -/
def Joins (p : Map X Y) (w : Y.obj 1) (a b : X.obj 0) : Prop :=
  ∃ t, atEnd t ⟨0,Nat.zero_lt_succ 1⟩ = a ∧ atEnd t ⟨1,Nat.lt_succ_self 1⟩ = b ∧ p.app t = w

variable {f : A → X.obj 0} {g : B → X.obj 0}

/-- Pairs of labels joined by an edge above w. -/
def Pairs (p : Map X Y) (w : Y.obj 1) (f : A → X.obj 0) (g : B → X.obj 0) :=
  {t : A × B // Joins p w (f t.1) (g t.2)}

namespace Pairs

/-- Projection to the initial label. -/ abbrev left (t : Pairs p w f g) := t.val.1
/-- Projection to the final label. -/ abbrev right (t : Pairs p w f g) := t.val.2

variable (k : KanFibration p) (l : Covers p (atEnd w 0) f) (r : Covers p (atEnd w 1) g)
include k

include l r in
/-- Under coverage at both endpoints each projection of the pair space is surjective. -/
theorem onto :
    Function.Surjective (@left _ _ p w _ _ f g) ∧
    Function.Surjective (@right _ _ p w _ _ f g) := by sorry

include l r in
/-- For separating covering families, transport above the edge gives a bijection of labels. -/
theorem bijection (i : Separates p f) (j : Separates p g) :
    ∃ m : A → B, Function.Injective m ∧ Function.Surjective m ∧
      ∀ x y, Joins p w (f x) (g y) ↔ m x = y := by sorry

end Pairs
end Arc
end WeakUnits.Pasting

namespace WeakUnits.Pasting.Arc
variable {X Y Z : Simp} {p : Map X Y} {q : Map Y Z} {a b c d : X.obj 0}
  {g h : Y.obj 1}

/-- For a path over a constant lower boundary, the given endpoints
    admit an extension of the specified path. -/
def Realizes (p : Map X Y) (q : Map Y Z) (a b : X.obj 0) :=
  ∀ w, atEnd w (Fin.castSucc (Fin.last 0)) = p.app a →
    atEnd w (Fin.last 1) = p.app b → Still q w → Joins p w a b

/-- Under the specified lifting and realization conditions, transport a joining edge back to the original generator labels. -/
theorem change_generators (k : KanFibration p) (m : KanFibration q)
    (e : p.app a = atEnd g 0) (f : p.app b = atEnd g 1)
    (same : q.app g = q.app h) (l : Rel q (p.app a) (p.app c))
    (left : Realizes p q a c) (right : Realizes p q b d) (new : Joins p h c d) :
    Joins p g a b := by sorry

end WeakUnits.Pasting.Arc
