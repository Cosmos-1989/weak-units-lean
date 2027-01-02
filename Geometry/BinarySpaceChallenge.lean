module
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Topology.Homotopy.Contractible
@[expose] public section

/-! # Binary products on the pure positive site

The tree for a product of two n-globes has one binary ordinal in the
specified direction. The site consists of pure trees and positive maps,
without an extra terminal object. The comparison below uses the Yoneda
presheaf itself and takes products with arbitrary simplicial parameters.
-/

namespace WeakUnits.Pasting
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
/-- The image of the final vertex. -/
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
end Arrow
namespace Graph
/-- The unique map to the ordinal [0]. -/
def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end Graph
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

/-- The identity map crosses only matching slots. -/
theorem cross_id {i j : Fin m} (h : Cross (Arrow.ident m) i j) : i = j :=
  Fin.ext (Nat.le_antisymm h.1 (Nat.le_of_lt_succ h.2))

/-- The identity map crosses each slot. -/
theorem self (i : Fin m) : Cross (Arrow.ident m) i i := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩

/-- A target interval has at most one crossing source interval. -/
theorem same_slot {f : Arrow m n} {i i' : Fin m} {j : Fin n}
    (a : Cross f i j) (b : Cross f i' j) : i = i' := by
  have bound {r s} (h : Cross f r j) (k : Cross f s j) : s.val ≤ r.val := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (f.mono _ _ _ _ lt) k.1) h.2
  exact Fin.ext (Nat.le_antisymm (bound b a) (bound a b))

/-- Crossings are preserved by composition. -/
theorem compose_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {j : Fin n} {l : Fin k}
    (a : Cross f i j) (b : Cross g j l) : Cross (f.comp g) i l :=
  ⟨Nat.le_trans (g.mono _ _ _ _ a.1) b.1,
    Nat.lt_of_lt_of_le b.2 (g.mono _ _ _ _ a.2)⟩

/-- A target slot crossed by a long interval is crossed by some constituent interval. -/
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

/-- A crossing for a composite factors through an intermediate slot. -/
theorem split_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {l : Fin k}
    (h : Cross (f.comp g) i l) : ∃ j, Cross f i j ∧ Cross g j l := by
  obtain ⟨j,a,b,c⟩ := slot_exists (g := g) l _ _ (f.bound _ (Nat.le_of_lt i.isLt))
    (f.bound _ i.isLt) h.1 h.2
  exact ⟨j,⟨a,b⟩,c⟩

/-- A wreath morphism is an ordinal map with one inner map per crossing. -/
structure Hom (X Y : Shape C) where
  outer : Arrow X.len Y.len
  inner : ∀ i j, Cross outer i j → C.hom (X.slot i) (Y.slot j)

variable {X Y Z T : Shape C}

/-- The outer map and its inner components determine a wreath morphism. -/
theorem Hom.ext {f g : Hom X Y} (eq : f.outer = g.outer)
    (h : ∀ i j a b, f.inner i j a = g.inner i j b) : f = g := by
  cases f
  cases g
  dsimp at eq h
  subst_vars
  cases funext fun i => funext fun j => funext fun e => h i j e e
  rfl

/-- The identity map of a wreath shape. -/
def unit (X : Shape C) : Hom X X where
  outer := Arrow.ident _
  inner i _ h := (cross_id h) ▸ C.unit (X.slot i)

/-- Compose inner arrows at the unique intermediate slot. -/
noncomputable def mul (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  outer := f.outer.comp g.outer
  inner i k h :=
    let j := Classical.choose (split_cross h)
    let pair := Classical.choose_spec (split_cross h)
    C.mul (f.inner i j pair.1) (g.inner j k pair.2)

/-- Each component of a composite is the product of its two crossing components. -/
theorem component (f : Hom X Y) (g : Hom Y Z) (i j k)
    (a : Cross f.outer i j) (b : Cross g.outer j k) (h : Cross (mul f g).outer i k) :
    (mul f g).inner i k h = C.mul (f.inner i j a) (g.inner j k b) := by
  have same (j' : Fin Y.len) (a' : Cross f.outer i j') (b' : Cross g.outer j' k) :
      C.mul (f.inner i j' a') (g.inner j' k b') = C.mul (f.inner i j a) (g.inner j k b) := by
    obtain rfl := same_slot b' b
    rfl
  exact same _ (Classical.choose_spec (split_cross h)).1 (Classical.choose_spec (split_cross h)).2

/-- The identity on the source is a left unit. -/
theorem left (f : Hom X Y) : mul (unit X) f = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i i j (self i) b a).trans (C.left _)

/-- The identity on the target is a right unit. -/
theorem right (f : Hom X Y) : mul f (unit Y) = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i j j b (self j) a).trans (C.right _)

/-- Wreath composition is associative. -/
theorem assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) :
    mul (mul f g) h = mul f (mul g h) := by
  refine Hom.ext rfl ?_
  intro i l a b
  obtain ⟨k,fgi,hk⟩ := split_cross (f := f.outer.comp g.outer) (g := h.outer) a
  obtain ⟨j,fi,gj⟩ := split_cross fgi
  erw [component _ _ _ _ _ fgi hk, component _ _ _ _ _ fi gj,
    component f (mul g h) _ _ _ fi (compose_cross gj hk), component g h _ _ _ gj hk]
  exact C.assoc _ _ _

/-- The horizontal m-string with terminal labels. -/
def horizontal (C : Cat) (m : Nat) : Shape C := ⟨m,fun _ => C.pt⟩

/-- The unique lift of an arbitrary outer map to a horizontal shape. -/
def lift (X : Shape C) (f : Arrow X.len m) : Hom X (horizontal C m) :=
  ⟨f,fun i _ _ => C.last (X.slot i)⟩

/-- Terminality forces all components of a map into a horizontal string. -/
theorem lift_unique (f : Hom X (horizontal C m)) : f = lift X f.outer :=
  Hom.ext rfl (fun _ _ a _ => C.unique (f.inner _ _ a))

/-- The ordinal map determines an arrow into a horizontal string. -/
theorem horizontal_ext {f g : Hom X (horizontal C m)} (h : f.outer = g.outer) : f = g :=
  (lift_unique f).trans ((congrArg (lift X) h).trans (lift_unique g).symm)

/-- Form strings of objects in C with a component map at each crossing. -/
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

/-- The terminal category Θ₀. -/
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

/-- The iterated wreath category Θₙ. -/
noncomputable def theta : Nat → Cat
  | 0 => base
  | n+1 => wreath (theta n)

namespace Support.Ordinal
/-- An ordinal map is active when it preserves both endpoints. -/
def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n

/-- An inert ordinal map includes a consecutive interval. -/
def Inert (f : Arrow m n) : Prop := ∀ i h, f.atV i h = f.first + i
end Support.Ordinal

namespace Positive
/-- A strictly increasing ordinal map. -/
def Increasing (f : Arrow m n) :=
  ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj

namespace Increasing

/-- Identity maps are strictly increasing. -/
theorem ident (m) : Increasing (Arrow.ident m) := fun _ _ _ _ h => h

/-- Increasing ordinal maps compose. -/
theorem comp {f : Arrow m n} {g : Arrow n k} (p : Increasing f) (q : Increasing g) :
    Increasing (f.comp g) := fun _ _ _ _ h => q _ _ _ _ (p _ _ _ _ h)
end Increasing

/-- A wide subcategory, specified without imposing a terminal-object
condition on the restricted category. -/
structure Wide (C : Cat) where
  has : ∀ {x y}, C.hom x y → Prop
  unit : ∀ x, has (C.unit x)
  comp : ∀ {x y z} {f : C.hom x y} {g : C.hom y z}, has f → has g → has (C.mul f g)

/-- The wide subcategory of all maps. -/
def Wide.all (C : Cat) : Wide C := ⟨fun _ => True,fun _ => trivial,fun _ _ => trivial⟩

/-- Keep strictly increasing outer maps whose components are allowed inside. -/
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

/-- A collection of objects containing the terminal point. -/
structure Subsite (W : Wide C) where
  mem : C.Obj → Prop
  pt : mem C.pt

namespace Subsite
variable {W : Wide C} (S : Subsite W)
/-- The full category on those objects. -/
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

/-- The allowed arrows with both endpoints in the subcategory. -/
def arrows : Wide S.cat where
  has f := W.has f
  unit x := W.unit x.val
  comp := W.comp
end Subsite

noncomputable section
namespace Rect
/-- A rectangular string of m copies of one inner shape. -/
def block (m : Nat) (x : C.Obj) : Shape C := ⟨m,fun _ => x⟩
/-- A leaf of a wreath tree gives a maximal generator. Vertices are maximal
only at a node with no columns. -/
noncomputable def maximal : (n : Nat) → (theta n).Obj → Nat → Prop
  | 0, _, d => d = 0
  | n+1, t, d => (Shape.len t = 0 ∧ d = 0) ∨
      ∃ i d', maximal n (Shape.slot t i) d' ∧ d = d'+1

/-- All maximal cells have the same dimension. -/
def Pure (n) (t : (theta n).Obj) := ∃ d, ∀ e, maximal n t e → e = d
end Rect

end
end Positive
end WeakUnits.Theta

/- The shapes, faces and lower-dimensional sections in the statement. -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Rect
noncomputable section
variable {n : Nat}

/-- The terminal point is pure. -/
theorem point_pure (n : Nat) : Pure n (theta n).pt := by
  cases n with
  | zero => exact ⟨0,fun _ e => e⟩
  | succ n =>
    refine ⟨0,?_⟩
    rintro e (⟨_,h⟩|⟨i,_⟩)
    · exact h
    exact Fin.elim0 i

/-- Recursively positive maps of Θₙ. -/
def positive (n : Nat) : Wide (theta n) :=
  Nat.rec (motive := fun k => Wide (theta k)) (Wide.all _) (fun _ w => w.step) n

/-- The full subcategory of pure shapes with the specified maps. -/
def trees (n : Nat) (w : Wide (theta n)) : Subsite w := ⟨Pure n,point_pure n⟩

/-- The n-globe. -/
def disk (n : Nat) : (theta n).Obj :=
  Nat.rec (motive := fun k => (theta k).Obj) () (fun _ x => block 1 x) n

/-- Two n-globes glued for composition in direction i. -/
def pair : (n : Nat) → Fin n → (theta n).Obj
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (block 2 (disk n)) (fun j => block 1 (pair n j)) i

/-- A globe is a point or a suspension of a lower globe. -/
def globe : (n : Nat) → (theta n).Obj → Prop
  | 0, _ => True
  | n+1, x => Shape.len x ≤ 1 ∧ ∀ i, globe n (Shape.slot x i)

/-- The shape has dimension strictly below n. -/
def lower : (n : Nat) → (theta n).Obj → Prop
  | 0, _ => False
  | n+1, x => ∀ i, lower n (Shape.slot x i)

/-- Inert arrows are interval inclusions with inert inner maps. -/
def inert : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Inert (Hom.outer f) ∧
      ∀ i j p, inert n (Hom.inner f i j p)

/-- An endpoint-preserving outer map whose components are active recursively. -/
def active : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Active (Hom.outer f) ∧
      ∀ i j p, active n (Hom.inner f i j p)

end
end WeakUnits.Theta.Positive.PureSite.Direct

namespace WeakUnits.Geometry.Sites
open CategoryTheory Theta.Positive
variable {C : Theta.Cat} {W : Wide C}

def Pos (_W : Wide C) := C.Obj

instance (W : Wide C) : SmallCategory (Pos W) where
  Hom x y := {f : C.hom x y // W.has f}
  id x := ⟨C.unit x,W.unit x⟩
  comp f g := ⟨C.mul f.val g.val,W.comp f.property g.property⟩
  id_comp f := Subtype.ext (C.left f.val)
  comp_id f := Subtype.ext (C.right f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

abbrev PositiveDiagram (W : Wide C) := (Pos W)ᵒᵖ ⥤ SSet.{0}

namespace Diagrams.Families
open MonoidalCategory
noncomputable section
variable {K L : SSet.{0}}

def tensorValue (X : PositiveDiagram W) (K : SSet.{0}) : PositiveDiagram W where
  obj t := X.obj t ⊗ K
  map f := X.map f ▷ K
  map_id t := by rw [X.map_id,id_whiskerRight]
  map_comp f g := by rw [X.map_comp,comp_whiskerRight]

def tensorMap {X Y : PositiveDiagram W} (p : X ⟶ Y) (u : K ⟶ L) :
    tensorValue X K ⟶ tensorValue Y L where
  app t := p.app t ⊗ₘ u
  naturality x y f := by
    change (X.map f ▷ K) ≫ (p.app y ⊗ₘ u) = (p.app x ⊗ₘ u) ≫ (Y.map f ▷ L)
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,p.naturality]

end
end Diagrams.Families
end WeakUnits.Geometry.Sites

namespace WeakUnits.Geometry.BinarySpace
open CategoryTheory Opposite Sites
open Theta.Positive.PureSite
open Theta.Positive.PureSite.Direct (trees globe inert active lower pair)
open Sites.Diagrams.Families (tensorValue tensorMap)
attribute [local instance 1500] CategoryTheory.CategoryStruct.toQuiver
noncomputable section
variable {n : ℕ}

/-- The unaugmented positive category of pure trees. -/
abbrev TreeSite (n : ℕ) := Pos (trees n (Direct.positive n)).arrows
abbrev Values (n : ℕ) := PositiveDiagram (trees n (Direct.positive n)).arrows
abbrev Pieces (z : TreeSite n) := Subfunctor (CategoryTheory.yoneda.obj z)

variable {z : TreeSite n}

/-- The common i-globe is the intersection of the two n-globes. Their
pushout identifies these two inclusions as all the inert top faces. -/
def BinarySquare (i : Fin n) (z : TreeSite n) : Prop :=
  ∃ (a b : TreeSite n) (s t : a ⟶ b) (u : Fin 2 → (b ⟶ z)),
    globe n a.val ∧ Theta.Positive.Rect.maximal n a.val i.val ∧
    b.val = Direct.disk n ∧ inert n s.val ∧ inert n t.val ∧
    Function.Injective u ∧ (∀ p : b ⟶ z, inert n p.val ↔ ∃ j, u j = p) ∧
    BicartesianSq s t (u 0) (u 1)

/-- All maps factoring through an inert globe, including its boundary. -/
def spine (z : TreeSite n) : Pieces z where
  obj x := {f | ∃ (y : TreeSite n) (a : x.unop ⟶ y) (b : y ⟶ z),
    globe n y.val ∧ inert n b.val ∧ a ≫ b = f}
  map := by
    rintro x y f _ ⟨u,a,b,g,i,rfl⟩
    exact ⟨u,f.unop ≫ a,b,g,i,Category.assoc _ _ _⟩

/-- The core enlarged by every section whose source has dimension below n. -/
def Region (R : Pieces z) : Prop :=
  ∀ (x : TreeSite n) (f : x ⟶ z),
    f ∈ R.obj (op x) ↔ f ∈ (spine z).obj (op x) ∨ lower n x.val

abbrev discrete := CategoryTheory.Functor.const (C := Type) SimplexCategoryᵒᵖ

abbrev inclusion (R : Pieces z) : R.toFunctor ⋙ discrete ⟶
    CategoryTheory.yoneda.obj z ⋙ discrete :=
  Functor.whiskerRight R.ι discrete

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- Weak equivalences of simplicial sets tested against Kan complexes. -/
def Weak {K L : SSet.{0}} (f : K ⟶ L) : Prop :=
  ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (MonoidalClosed.pre f).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- Restriction has the lifting property for all relative parameters. -/
def Extends {F G : Values n} (v : F ⟶ G) (T : Values n) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L), Mono i →
    ∀ (p : tensorValue G K ⟶ T) (q : tensorValue F L ⟶ T),
      tensorMap v (𝟙 K) ≫ p = tensorMap (𝟙 F) i ≫ q →
      ∃ u : tensorValue G L ⟶ T, tensorMap (𝟙 G) i ≫ u = p ∧ tensorMap v (𝟙 L) ≫ u = q

/-- Injective fibrancy plus the Segal condition for every pure tree. -/
def Local (T : Values n) : Prop :=
  (∀ {F G : Values n} (i : F ⟶ G), Mono i → (∀ x, Weak (i.app x)) →
    ∀ p : F ⟶ T, ∃ q : G ⟶ T, i ≫ q = p) ∧
  ∀ z : TreeSite n, Extends (inclusion (spine z)) T

/-- The restriction between the two represented mapping spaces is a
trivial fibration and a homotopy equivalence. Its geometric realization
is a homotopy equivalence with contractible point fibres. -/
def Geometric {F G : Values n} (v : F ⟶ G) (T : Values n) : Prop :=
  ∃ (X Y : SSet.{0}) (r : X ⟶ Y)
    (p : ∀ K : SSet.{0}, (K ⟶ X) ≃ (tensorValue G K ⟶ T))
    (q : ∀ K : SSet.{0}, (K ⟶ Y) ≃ (tensorValue F K ⟶ T)),
    SSet.KanComplex X ∧ SSet.KanComplex Y ∧
    (∀ {K L : SSet.{0}} (i : K ⟶ L) (f : L ⟶ X),
      p K (i ≫ f) = tensorMap (𝟙 G) i ≫ p L f) ∧
    (∀ {K L : SSet.{0}} (i : K ⟶ L) (f : L ⟶ Y),
      q K (i ≫ f) = tensorMap (𝟙 F) i ≫ q L f) ∧
    (∀ {K : SSet.{0}} (f : K ⟶ X), q K (f ≫ r) = tensorMap v (𝟙 K) ≫ p K f) ∧
    (∀ {K L : SSet.{0}} (i : K ⟶ L), Mono i → HasLiftingProperty i r) ∧
    Weak r ∧ (∃ s, paths (𝟙 X) (r ≫ s) ∧ paths (𝟙 Y) (s ≫ r)) ∧
    (∃ E : ContinuousMap.HomotopyEquiv (SSet.toTop.obj X) (SSet.toTop.obj Y),
      E.toFun = (SSet.toTop.map r).hom) ∧
    ∀ y, ContractibleSpace ((SSet.toTop.map r).hom ⁻¹' {y})

/-- For n = 4 this covers all four binary products in Lemma 12.2.
The displayed map of mapping spaces represents restriction on all families. -/
theorem lemma_12_2 (n : ℕ) (i : Fin n) :
    ∃ z : TreeSite n, z.val = pair n i ∧ BinarySquare i z ∧
      (∃! R : Pieces z, Region R) ∧
      ∀ R : Pieces z, Region R →
        (∀ (x : TreeSite n) (f : x ⟶ z), f ∈ R.obj (op x) ↔ ¬ active n f.val) ∧
        Mono (inclusion R) ∧
        ∀ T : Values n, Local T → Extends (inclusion R) T ∧ Geometric (inclusion R) T := by
  sorry

end
end WeakUnits.Geometry.BinarySpace
