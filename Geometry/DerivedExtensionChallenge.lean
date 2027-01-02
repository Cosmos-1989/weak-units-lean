module
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
@[expose] public section

/-!
# Ordinary and derived left extension on the positive site

The wreath categories and the wide subcategories of positive maps use
the ordinal conventions of the density challenge. Both localization
tests concern the same left Kan extension of simplicial presheaves.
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

noncomputable def site : (n : Nat) → Wide (theta n) :=
  Nat.rec (motive := fun j => Wide (theta j)) (Wide.all _) (fun _ W => W.step)

end Positive
end Theta
end WeakUnits

namespace WeakUnits.Geometry
open CategoryTheory
open Theta.Positive

namespace Sites
variable {C : Theta.Cat}

def Shape (C : Theta.Cat) := C.Obj

instance (C : Theta.Cat) : SmallCategory (Shape C) where
  Hom := C.hom
  id := C.unit
  comp := C.mul
  id_comp := C.left
  comp_id := C.right
  assoc := C.assoc

def Pos (_W : Wide C) := C.Obj

instance (W : Wide C) : SmallCategory (Pos W) where
  Hom x y := {f : C.hom x y // W.has f}
  id x := ⟨C.unit x,W.unit x⟩
  comp f g := ⟨C.mul f.val g.val,W.comp f.property g.property⟩
  id_comp f := Subtype.ext (C.left f.val)
  comp_id f := Subtype.ext (C.right f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

def inclusion (W : Wide C) : Pos W ⥤ Shape C where
  obj x := x
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl
end Sites

end WeakUnits.Geometry

/-! ## Invertible transformations between simplicial maps -/
namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L : SSet.{u}}
/-- The nerve of the groupoid with one arrow between any two of its two objects. -/
def interval : SSet.{u} where
  obj a := ULift.{u} (Fin (a.unop.len + 1) → Fin 2)
  map d := ↾fun t => ⟨t.down ∘ d.unop.toOrderHom⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro; rfl

/-- Inclusion at the specified endpoint. -/
def atBit (K : SSet.{u}) (i : Fin 2) : K ⟶ interval ⊗ K where
  app _ := ↾fun x => (⟨fun _ => i⟩,x)
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl

/-- A transformation indexed by the walking isomorphism. -/
def Related (f g : K ⟶ L) : Prop :=
  ∃ H : interval ⊗ K ⟶ L, atBit K 0 ≫ H = f ∧ atBit K 1 ≫ H = g

/-- Both composites are equivalent to the identity. -/
structure Inverses (f : K ⟶ L) (s : L ⟶ K) : Prop where
  unit : Related (𝟙 K) (f ≫ s)
  counit : Related (𝟙 L) (s ≫ f)

/-- Internal functor object. -/
abbrev diagrams (K L : SSet.{u}) := (ihom K).obj L
end
end WeakUnits.Geometry.SimplicialHo

/-! ## The full subcategory on diagrams that invert the marked arrows -/
namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed SimplicialHo
open scoped Simplicial
noncomputable section
universe u
variable {X Y T : SSet.{u}}

/-- An edge with its two endpoints. -/
def edgeOf (a : X _⦋1⦌) : X.Edge (X.δ 1 a) (X.δ 0 a) := Edge.mk a rfl rfl

/-- An edge is invertible in the homotopy category. -/
def IsoEdge (a : X _⦋1⦌) : Prop := IsIso (SSet.HomotopyCategory.homMk (edgeOf (X := X) a))

/-- Maps are the vertices of the internal hom. -/
def vertices (Y X : SSet.{u}) : (Y ⟶ X) ≃ (diagrams Y X) _⦋0⦌ :=
  curryHomEquiv'.trans (SSet.unitHomEquiv _)

/-- Impose the vertex condition on every vertex of each simplex. -/
def full {X : SSet.{u}} (P : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj a := { x | ∀ f : a ⟶ op ⦋0⦌, P (X.map f x) }
  map {a b} f x h := by
    intro g
    exact (congrArg P (ConcreteCategory.congr_hom (X.map_comp f g) x)).mp (h (f ≫ g))

namespace Marked
/-- All marked edges are sent to equivalences. -/
def Inverts (W : X _⦋1⦌ → Prop) (f : X ⟶ T) :=
  ∀ e, W e → IsoEdge (X := T) (f.app _ e)

/-- Select diagrams by inversion of the marked arrows. -/
def selected (W : X _⦋1⦌ → Prop) (T : SSet.{u}) (z : (diagrams X T) _⦋0⦌) :=
  Inverts W ((vertices X T).symm z)

/-- The full simplicial subcategory of inverting functors. -/
abbrev inverting (W : X _⦋1⦌ → Prop) (T : SSet.{u}) : SSet.{u} := full (selected W T)

/-- Include all simplices whose vertices are inverting functors. -/
abbrev inclusion (W : X _⦋1⦌ → Prop) (T : SSet.{u}) :
    inverting W T ⟶ diagrams X T := (full (selected W T)).ι
end Marked
end
end WeakUnits.Geometry.Joyal

namespace WeakUnits.Geometry.DiagramCriterion
open CategoryTheory MonoidalClosed
open scoped Simplicial
open SimplicialHo (diagrams Inverses)
open Joyal.Marked (Inverts inverting inclusion)
noncomputable section
variable {X : SSet.{1}}
/-- The marked 1-simplices are exactly the weak arrows. -/
abbrev arrowsOf {A : Type 1} [Category.{0} A] (W : MorphismProperty A)
    (e : (CategoryTheory.nerve A) _⦋1⦌) : Prop := W e.hom

/-- In every quasicategory target, restriction is an equivalence onto the
full functor quasicategory spanned by the inverting diagrams. -/
structure Universal {A : Type 1} [Category.{0} A] (W : MorphismProperty A)
    (i : CategoryTheory.nerve A ⟶ X) : Prop where
  target : X.Quasicategory
  arrows : Inverts (arrowsOf W) i
  restriction : ∀ (T : SSet.{1}) [T.Quasicategory],
    ∃ (r : diagrams X T ⟶ inverting (arrowsOf W) T) (s : inverting (arrowsOf W) T ⟶ diagrams X T),
      r ≫ inclusion (arrowsOf W) T = (pre i).app T ∧ Inverses r s

end
end WeakUnits.Geometry.DiagramCriterion

namespace WeakUnits.Geometry.DerivedExtension
open CategoryTheory MonoidalClosed
open Theta (theta)
open Theta.Positive (site)
open Sites (Pos Shape inclusion)
open DiagramCriterion (Universal)
open SimplicialHo (diagrams)
noncomputable section

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- The weak arrows in either presheaf category are objectwise
Kan–Quillen weak equivalences, with no fibrancy condition on the inputs. -/
def pointwise (J : Type) [SmallCategory J] : MorphismProperty (J ⥤ SSet.{0}) :=
  fun _ _ f => ∀ i, ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (pre (f.app i)).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- After any postcomposition, restriction along the source localization
induces a bijection on classes of coherent transformations into the factor.
The equation fixes its restriction to be the given original functor. -/
def Absolute {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (L : A ⥤ B) {X Y : SSet.{1}} (i : nerve A ⟶ X) (j : nerve B ⟶ Y) (p : X ⟶ Y) :=
  i ≫ p = nerveMap L ≫ j ∧
  ∀ (T : SSet.{1}) [T.Quasicategory] (u : Y ⟶ T) (c : (diagrams X T).HomotopyCategory),
    Function.Bijective (fun h : c ⟶ SSet.HomotopyCategory.mk (Joyal.vertices X T (p ≫ u)) =>
      (SSet.mapHomotopyCategory ((pre i).app T)).map h)

/-- The same ordinary left Kan extension has an invertible comparison
with its absolute left derived functor at both levels of localization. -/
def Computes {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (W : MorphismProperty A) (V : MorphismProperty B) (L : A ⥤ B) : Prop :=
  (∃ (G : W.Localization ⥤ V.Localization) (e : W.Q ⋙ G ≅ L ⋙ V.Q),
    G.IsLeftDerivedFunctor e.hom W ∧
      ∀ (E : Type 1) [Category.{1} E] (R : V.Localization ⥤ E),
        (G ⋙ R).IsLeftDerivedFunctor
          ((Functor.associator W.Q G R).inv ≫ Functor.whiskerRight e.hom R) W) ∧
  ∃ (X Y : SSet.{1}) (i : nerve A ⟶ X) (j : nerve B ⟶ Y) (p : X ⟶ Y),
    Universal W i ∧ Universal V j ∧ Absolute L i j p

/-- Lemma 7.3 on the inclusion of all positive maps in the full wreath site. -/
theorem lemma_7_3 (n : ℕ) :
    let I := (Pos (site n))ᵒᵖ
    let J := (Shape (theta n))ᵒᵖ
    let i := (inclusion (site n)).op
    ∃ (L : (I ⥤ SSet.{0}) ⥤ (J ⥤ SSet.{0}))
      (η : 𝟭 _ ⟶ L ⋙ (Functor.whiskeringLeft I J SSet.{0}).obj i),
      (∀ F, (L.obj F).IsLeftKanExtension (η.app F)) ∧
      (∀ {F G} (f : F ⟶ G), Mono f → Mono (L.map f)) ∧
      (∀ {F G} (f : F ⟶ G), pointwise I f → pointwise J (L.map f)) ∧
      Computes (pointwise I) (pointwise J) L := by
  sorry

end
end WeakUnits.Geometry.DerivedExtension
