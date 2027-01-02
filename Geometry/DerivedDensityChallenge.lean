module
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
@[expose] public section

/-!
# Derived rectangular density for the positive and pure tree sites

The sites, rectangular functors, globes and inert faces are given in
ordinal coordinates. The density test uses an actual right Kan extension
of an injectively fibrant replacement of the restriction. Its localized
form requires an absolute right derived functor and identifies the unit.
-/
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
/-- The identity on a finite ordinal. -/ def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
/-- The composite of two ordinal maps. -/ def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
/-- Image of the initial vertex. -/ def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
end Arrow
namespace Graph
/-- The unique map to the ordinal [0]. -/ def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end Graph
end Pasting
/- The iterated wreath category. -/
namespace Theta
open Pasting
/-- A small category of shapes with a chosen terminal point. -/ structure Cat where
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
/-- A functor between shape categories. -/ structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.hom x y → D.hom (obj x) (obj y)
  ident : ∀ x, map (C.unit x) = D.unit (obj x)
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z), map (C.mul f g) = D.mul (map f) (map g)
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

/-- The identity map of a wreath shape. -/ def unit (X : Shape C) : Hom X X where
  outer := Arrow.ident _
  inner i _ h := (cross_id h) ▸ C.unit (X.slot i)

/-- Compose inner arrows at the unique intermediate slot. -/ noncomputable def mul (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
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

/-- The horizontal m-string with terminal labels. -/ def horizontal (C : Cat) (m : Nat) : Shape C := ⟨m,fun _ => C.pt⟩

/-- The unique lift of an arbitrary outer map to a horizontal shape. -/
def lift (X : Shape C) (f : Arrow X.len m) : Hom X (horizontal C m) :=
  ⟨f,fun i _ _ => C.last (X.slot i)⟩

/-- Terminality forces all components of a map into a horizontal string. -/
theorem lift_unique (f : Hom X (horizontal C m)) : f = lift X f.outer :=
  Hom.ext rfl (fun _ _ a _ => C.unique (f.inner _ _ a))

/-- The ordinal map determines an arrow into a horizontal string. -/
theorem horizontal_ext {f g : Hom X (horizontal C m)} (h : f.outer = g.outer) : f = g :=
  (lift_unique f).trans ((congrArg (lift X) h).trans (lift_unique g).symm)

/-- Form strings of objects in C with a component map at each crossing. -/ noncomputable def wreath (C : Cat) : Cat where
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

/-- The terminal category Θ₀. -/ def base : Cat where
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

/-- The iterated wreath category Θₙ. -/ noncomputable def theta : Nat → Cat
  | 0 => base
  | n+1 => wreath (theta n)

namespace Support.Ordinal
/-- An inert ordinal map includes a consecutive interval. -/
def Inert (f : Arrow m n) : Prop := ∀ i h, f.atV i h = f.first + i
end Support.Ordinal

namespace Positive
/-- A strictly increasing ordinal map. -/ def Increasing (f : Arrow m n) :=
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

/-- The wide subcategory of all maps. -/ def Wide.all (C : Cat) : Wide C := ⟨fun _ => True,fun _ => trivial,fun _ _ => trivial⟩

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

end Positive
end Theta
namespace Theta.Positive
variable {C D : Cat}
/-- A functor of the ambient categories preserving the specified wide subcategories. -/
structure Index (W : Wide C) (V : Wide D) extends Fun C D where
  keep : ∀ {x y} {f : C.hom x y}, W.has f → V.has (map f)
variable {D : Cat} {W : Wide C} {V : Wide D}
/-- A collection of objects containing the terminal point. -/ structure Subsite (W : Wide C) where
  mem : C.Obj → Prop
  pt : mem C.pt

namespace Subsite
variable (S : Subsite W)
/-- The full category on those objects. -/ def cat : Cat where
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

/-- The allowed arrows with both endpoints in the subcategory. -/ def arrows : Wide S.cat where
  has f := W.has f
  unit x := W.unit x.val
  comp := W.comp
/-- The inclusion of the subcategory. -/ def root : Index S.arrows W where
  obj a := a.val
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := h

/-- Factor a functor through a subcategory containing its image. -/
def narrow (F : Index V W) (h : ∀ a, S.mem (F.obj a)) : Index V S.arrows where
  obj a := ⟨_,h a⟩
  map f := F.map f
  ident := F.ident
  comp := F.comp
  keep u := F.keep u
end Subsite

end Theta.Positive
namespace Theta
open Pasting (Arrow)
namespace Positive
noncomputable section
variable {C : Cat} {x y z : C.Obj} {m n k : Nat}
namespace Rect
variable {D : Cat} {V : Wide D} {W : Wide C}

/-- The product of the simplex category and C. -/ def delta (C : Cat) : Cat where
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

/-- Allow injective maps in the outer coordinate and admissible inner maps. -/ def inj (W : Wide C) : Wide (delta C) where
  has f := Increasing f.1 ∧ W.has f.2
  unit _ := ⟨Increasing.ident _,W.unit _⟩
  comp u v := ⟨u.1.comp v.1,W.comp u.2 v.2⟩

/-- Outer coordinate first. -/
def product : Nat → Cat :=
  Nat.rec base (fun _ C => delta C)
/-- A rectangular string of m copies of one inner shape. -/ def block (m : Nat) (x : C.Obj) : Shape C := ⟨m,fun _ => x⟩

/-- The wreath map with identical inner components at every crossing. -/
def uniform (f : Arrow m n) (a : C.hom x y) : Hom (block m x) (block n y) :=
  ⟨f,fun _ _ _ => a⟩

/-- Rectangular inclusion preserves identities. -/
theorem block_unit (m : Nat) (x : C.Obj) :
    uniform (Arrow.ident m) (C.unit x) = unit (block m x) := by
  refine Hom.ext rfl ?_
  intro i j h _
  obtain rfl := cross_id h
  rfl

/-- Rectangular inclusion preserves composites. -/
theorem block_mul (f : Arrow m n) (g : Arrow n k) (a : C.hom x y) (b : C.hom y z) :
    uniform (f.comp g) (C.mul a b) = mul (uniform f a) (uniform g b) := by
  refine Hom.ext rfl ?_
  intro i j _ h
  obtain ⟨l,u,v⟩ := split_cross (f := f) (g := g) h
  exact (component (uniform f a) (uniform g b) i l j u v h).symm

/-- Extend the rectangular functor by a new outer coordinate. -/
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

/-- All maximal cells have the same dimension. -/ def Pure (n) (t : (theta n).Obj) := ∃ d, ∀ e, maximal n t e → e = d
end Rect

end
end Positive
end Theta
namespace Theta.Positive.PureSite.Direct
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

/-- The full subcategory of pure shapes with the specified maps. -/
def trees (n : Nat) (w : Wide (theta n)) : Subsite w := ⟨Pure n,point_pure n⟩
/-- A globe is a point or a suspension of a lower globe. -/ def globe : (n : Nat) → (theta n).Obj → Prop
  | 0, _ => True
  | n+1, x => Shape.len x ≤ 1 ∧ ∀ i, globe n (Shape.slot x i)
/-- Inert arrows are interval inclusions with inert inner maps. -/ def inert : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Inert (Hom.outer f) ∧
      ∀ i j p, inert n (Hom.inner f i j p)
/-- The last field is the rectangular functor. -/
structure Grid (n : Nat) where
  ambient : Wide (theta n)
  axes : Wide (product n)
  row : Index axes ambient

namespace Grid

/-- The unique rectangular shape in dimension zero. -/ def point : Grid 0 :=
  ⟨Wide.all _,Wide.all _,⟨⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩⟩

/-- Add one rectangular direction using positive maps. -/
def up (G : Grid n) : Grid (n+1) := ⟨G.ambient.step,inj G.axes,next G.row⟩

/-- The recursive inclusion of rectangular shapes into Θₙ. -/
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

/-- Include the face maps among the allowed positive maps. -/ def allFaces : Index A.maps G.ambient where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := A.inc h

/-- Include the face maps on pure shapes. -/ def pureFaces : Index (trees n A.maps).arrows (trees n G.ambient).arrows where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep h := A.inc h

/-- Restrict the globe inclusion to the pure face category. -/ def pureBalls : Index A.balls.arrows (trees n A.maps).arrows :=
  (trees n A.maps).narrow A.balls.root (fun x => A.disks _ x.property)

/-- The rectangular functor with target restricted to pure shapes. -/ def pureRows : Index G.axes (trees n G.ambient).arrows :=
  (trees n G.ambient).narrow G.row A.rows

end Faces

end Grid
end
end Theta.Positive.PureSite.Direct
end WeakUnits

namespace WeakUnits.Geometry.Sites
open CategoryTheory Theta.Positive
variable {C : Theta.Cat} {W : Wide C} {D : Theta.Cat} {V : Wide D}

def Pos (_W : Wide C) := C.Obj

instance (W : Wide C) : SmallCategory (Pos W) where
  Hom x y := {f : C.hom x y // W.has f}
  id x := ⟨C.unit x,W.unit x⟩
  comp f g := ⟨C.mul f.val g.val,W.comp f.property g.property⟩
  id_comp f := Subtype.ext (C.left f.val)
  comp_id f := Subtype.ext (C.right f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

abbrev PositiveDiagram (W : Wide C) := (Pos W)ᵒᵖ ⥤ SSet.{0}

def index (L : Index V W) : Pos V ⥤ Pos W where
  obj x := L.obj x
  map f := ⟨L.map f.val,L.keep f.property⟩
  map_id x := Subtype.ext (L.ident x)
  map_comp f g := Subtype.ext (L.comp f.val g.val)

end WeakUnits.Geometry.Sites

namespace WeakUnits.Geometry.DerivedDensity
open CategoryTheory MonoidalClosed
open Theta.Positive Theta.Positive.PureSite.Direct Sites
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- The weak arrows in either presheaf category are objectwise
Kan–Quillen weak equivalences, with no fibrancy condition on the inputs. -/
def pointwise (J : Type) [SmallCategory J] : MorphismProperty (J ⥤ SSet.{0}) :=
  fun _ _ f => ∀ i, ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (pre (f.app i)).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- Injective fibrancy is tested against all objectwise trivial monomorphisms. -/
def Fibrant (T : PositiveDiagram V) : Prop :=
  ∀ {A B : PositiveDiagram V} (i : A ⟶ B), Mono i →
    pointwise _ i → ∀ p : A ⟶ T, ∃ q : B ⟶ T, i ≫ q = p

abbrev res (L : Index V W) : PositiveDiagram W ⥤ PositiveDiagram V :=
  (Functor.whiskeringLeft _ _ _).obj (index L).op

abbrev ran (L : Index V W) : PositiveDiagram V ⥤ PositiveDiagram W :=
  Functor.ran (H := SSet.{0}) (index L).op

abbrev adj (L : Index V W) : res L ⊣ ran L :=
  (index L).op.ranAdjunction SSet.{0}

/-- Applied to the inert globe inclusion, this is the Segal condition.
Applied to the rectangular functor, it is the derived density conclusion. -/
def Dense (L : Index V W) (F : PositiveDiagram W) : Prop :=
  ∃ (T : PositiveDiagram V) (u : (res L).obj F ⟶ T),
    Mono u ∧ pointwise _ u ∧ Fibrant T ∧
    pointwise _ ((adj L).unit.app F ≫ (ran L).map u)

/-- A single derived adjunction works for the whole class of diagrams.
The equation identifies its unit through the two comparisons. -/
def AtLocalization (L : Index V W) (S : PositiveDiagram W → Prop)
    (P : MorphismProperty (PositiveDiagram W)) (Q : MorphismProperty (PositiveDiagram V)) :
    Prop :=
  ∃ (R : P.Localization ⥤ Q.Localization) (G : Q.Localization ⥤ P.Localization)
    (e : P.Q ⋙ R ≅ res L ⋙ Q.Q) (α : ran L ⋙ P.Q ⟶ Q.Q ⋙ G) (a : R ⊣ G),
    G.IsRightDerivedFunctor α Q ∧
    (∀ (E : Type 1) [Category.{1} E] (H : P.Localization ⥤ E),
      (G ⋙ H).IsRightDerivedFunctor (Functor.whiskerRight α H ≫
        (Functor.associator Q.Q G H).hom) Q) ∧
    (∀ F, a.unit.app (P.Q.obj F) ≫ G.map (e.hom.app F) =
      P.Q.map ((adj L).unit.app F) ≫ α.app ((res L).obj F)) ∧
    ∀ F, S F → IsIso (a.unit.app (P.Q.obj F)) ∧
      ∀ X, Function.Bijective (R.map : (X ⟶ P.Q.obj F) → (R.obj X ⟶ R.obj (P.Q.obj F)))

def Recovery (L : Index V W) (S : PositiveDiagram W → Prop) : Prop :=
  (∀ F, S F → Dense L F) ∧ AtLocalization L S (pointwise _) (pointwise _)

/-- Lemma 7.2. Both sites are tested for every simplicial presheaf.
In each hypothesis the Segal map uses only the inert faces of globes. -/
theorem lemma_7_2 (n : ℕ) :
    Nonempty (Grid.standard n).Faces ∧
    ∀ A : (Grid.standard n).Faces,
      Recovery (Grid.standard n).row
        (fun F => Dense A.balls.root ((index A.allFaces).op ⋙ F)) ∧
      Recovery A.pureRows
        (fun F => Dense A.pureBalls ((index A.pureFaces).op ⋙ F)) := by
  sorry

end
end WeakUnits.Geometry.DerivedDensity
