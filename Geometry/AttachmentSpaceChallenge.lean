module
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

@[expose] public section

/-! # Free attachments and the simplicial pushout on Θ₄

The generating globes are explicit wreath trees. The boundary consists
of the nonactive maps and an attaching map is specified by two faces.
The old and new nerves may be any solutions of the indicated universal
properties. The comparison is tested for every pushout cocone in simplicial
presheaves and every injectively fibrant Segal target.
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
/-- Image of the terminal vertex. -/ def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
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

namespace Support.Ordinal
variable {m n : Nat}

def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n

def Inert (f : Arrow m n) : Prop := ∀ i h, f.atV i h = f.first + i

end Support.Ordinal
namespace Positive.PureSite.Direct
noncomputable section
def globe : (n : Nat) → (theta n).Obj → Prop
  | 0, _ => True
  | n+1, x => Shape.len x ≤ 1 ∧ ∀ i, globe n (Shape.slot x i)

def inert : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Inert (Hom.outer f) ∧
      ∀ i j p, inert n (Hom.inner f i j p)

def active : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Active (Hom.outer f) ∧
      ∀ i j p, active n (Hom.inner f i j p)

end
end Positive.PureSite.Direct
end Theta
end WeakUnits

namespace WeakUnits.Geometry.Sites
open CategoryTheory MonoidalCategory
noncomputable section
variable {C : Theta.Cat}
def Shape (C : Theta.Cat) := C.Obj

instance (C : Theta.Cat) : SmallCategory (Shape C) where
  Hom := C.hom
  id := C.unit
  comp := C.mul
  id_comp := C.left
  comp_id := C.right
  assoc := C.assoc

abbrev Full (C : Theta.Cat) := (Shape C)ᵒᵖ ⥤ SSet.{0}

variable {F G : Full C} {K L : SSet.{0}}

def tensor (F : Full C) (K : SSet.{0}) : Full C where
  obj i := F.obj i ⊗ K
  map d := F.map d ▷ K
  map_id i := by rw [F.map_id,id_whiskerRight]
  map_comp d e := by rw [F.map_comp,comp_whiskerRight]

def tensorMap (a : F ⟶ G) (b : K ⟶ L) : tensor F K ⟶ tensor G L where
  app i := a.app i ⊗ₘ b
  naturality i j d := by
    change (F.map d ▷ K) ≫ (a.app j ⊗ₘ b) = (a.app i ⊗ₘ b) ≫ (G.map d ▷ L)
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,a.naturality]

end
end WeakUnits.Geometry.Sites

namespace WeakUnits.Theta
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

/-- The two inert faces cover nonactive maps and coincide exactly over their common boundary. -/ structure GlobeFaces {C : Cat} (S : Support C) (z w : C.Obj) where
  face : Bool → C.hom z w
  embedded : ∀ e, S.inert (face e)
  misses : ∀ e, ¬ S.active (face e)
  cover : ∀ {x} (f : C.hom x w), ¬ S.active f → ∃ e, ∃ g, C.mul g (face e) = f
  meet : ∀ {x} (f g : C.hom x z),
    C.mul f (face false) = C.mul g (face true) ↔ f = g ∧ ¬ S.active f

end WeakUnits.Theta

namespace WeakUnits.Theta.Site
/-- A contravariant diagram of sets. -/ structure SetPre (C : Cat) where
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
/-- A map of set-valued presheaves. -/ structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
/-- A family of sections closed under restriction. -/ structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)
/-- The entire presheaf as a subpresheaf. -/ def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩
/-- Inclusion of subpresheaves. -/ def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s
variable {A B D : Part X}
/-- A natural labelling on a specified subpresheaf. -/ structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s),
    val (X.res f s) (A.stable f h) = K.res f (val s h)
namespace Label
/-- Restrict a labelling to a smaller domain. -/ def restr (b : Label B K) (h : Below A B) : Label A K where
  val x e := b.val x (h x e)
  natural f x e := b.natural f _ (h x e)
end Label
/-- Existence and uniqueness of extensions to the larger subpresheaf. -/ structure UniqueOn (K : SetPre C) (A B : Part X) : Prop where
  inc : Below A B
  onto : ∀ p : Label A K, ∃ q : Label B K, q.restr inc = p
  one : ∀ p q : Label B K, p.restr inc = q.restr inc → p = q
end WeakUnits.Theta.Site

namespace WeakUnits.Theta.Site
/-- The constant presheaf of sets with fibre E. -/ def discrete (C : Cat) (E : Type) : SetPre C :=
  ⟨fun _ => E,fun _ => id,fun _ => rfl,fun _ _ _ => rfl⟩
end WeakUnits.Theta.Site

namespace WeakUnits.Theta.GlobularTest
open Site
variable {C : Cat} {S : Support C} {L H K : SetPre C}
    {I : Type} {w z : C.Obj}

/-- Membership in the union of all inert globes. -/
def Core (S : Support C) (z : C.Obj) (A : Part (yo z)) : Prop :=
  ∀ {x} (f : C.hom x z), A.has f ↔
    ∃ y, ∃ a : C.hom x y, ∃ b : C.hom y z, S.globe y ∧ S.inert b ∧ C.mul a b = f

/-- Labels on each Segal core extend uniquely across the representable. -/ def Strict (S : Support C) (K : SetPre C) : Prop :=
  ∀ z A, Core S z A → UniqueOn K A (full _)

/-- A universal extension among all strict Segal presheaves on the site. -/
structure Free (d : GlobeFaces S z w) (l : NatMap L H) (t : I → H.obj w)
    (a : I → Bool → L.obj z) : Prop where
  strict : Strict S H
  sides : ∀ i e, H.res (d.face e) (t i) = l.app (a i e)
  universal : ∀ {M}, Strict S M →
    ∀ (p : NatMap L M) (b : I → M.obj w), (∀ i e, M.res (d.face e) (b i) = p.app (a i e)) →
    ∃ q : NatMap H M, (∀ {x} (v : L.obj x), q.app (l.app v) = p.app v) ∧
      (∀ i, q.app (t i) = b i) ∧ ∀ r : NatMap H M,
      (∀ {x} (v : L.obj x), r.app (l.app v) = p.app v) → (∀ i, r.app (t i) = b i) → r = q

end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.GlobularTest
open Site
variable {D : Cat} {R : Support D} {y u : D.Obj} {A B : SetPre D} {I : Type}

/-- The two cells agree on both codimension-one faces. -/
def Parallel (d : GlobeFaces R y u) (p : I → Bool → B.obj u) :=
  ∀ i e, B.res (d.face e) (p i false) = B.res (d.face e) (p i true)

/-- A two-generator has two nonidentity parallel one-cells as sides. -/
def Positive (d : GlobeFaces R y u) (l : NatMap A B) (p : I → Bool → B.obj u) :=
  Parallel d p ∧ ∀ i e, ¬ ∃ a, l.app a = p i e
end WeakUnits.Theta.GlobularTest

namespace WeakUnits.Theta.Site
variable {C : Cat} {X : SetPre C}
def Part.asPre (A : Part X) : SetPre C where
  obj x := { s : X.obj x // A.has s }
  res f s := ⟨_,A.stable f s.property⟩
  ident s := Subtype.ext (X.ident s.val)
  comp f g s := Subtype.ext (X.comp f g s.val)

end WeakUnits.Theta.Site

namespace WeakUnits.Theta.NerveStep
open Site
variable {C : Cat}
/-- One summand for each generator, without identifying repeated faces. -/
def copies (I : Type) (P : SetPre C) : SetPre C where
  obj x := Σ _ : I, P.obj x
  res f q := ⟨q.1,P.res f q.2⟩
  ident q := congrArg (Sigma.mk q.1) (P.ident q.2)
  comp f g q := congrArg (Sigma.mk q.1) (P.comp f g q.2)

end WeakUnits.Theta.NerveStep

namespace WeakUnits.Geometry.AttachmentSpace
open CategoryTheory Opposite MonoidalClosed Sites
open Theta (theta)
open Theta.Positive.PureSite.Direct (globe active inert)
attribute [local instance 1500] CategoryTheory.CategoryStruct.toQuiver
noncomputable section
variable {n : ℕ} {C : Theta.Cat} {t : Shape (theta n)}

abbrev Pieces (t : Shape (theta n)) := Subfunctor (CategoryTheory.yoneda.obj t)

/-- The Segal core consists exactly of sections carried by inert globes. -/
def Core (A : Pieces t) : Prop :=
  ∀ (x : Shape (theta n)) (f : x ⟶ t), f ∈ A.obj (op x) ↔
    ∃ (y : Shape (theta n)) (a : x ⟶ y) (b : y ⟶ t),
      globe n y ∧ inert n b ∧ a ≫ b = f

abbrev discrete := CategoryTheory.Functor.const (C := Type) SimplexCategoryᵒᵖ

/-- For the core test write the entire representable as its top subobject. -/
abbrev toTop (A : Pieces t) : A.toFunctor ⋙ discrete ⟶
    (⊤ : Pieces t).toFunctor ⋙ discrete :=
  Functor.whiskerRight (Subfunctor.homOfLe (show A ≤ ⊤ from le_top)) discrete

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- Weak equivalences of simplicial sets tested against Kan complexes. -/
def Weak {K L : SSet.{0}} (f : K ⟶ L) : Prop :=
  ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (MonoidalClosed.pre f).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- Restriction has the lifting property for all relative parameters. -/
def Extends {F G : Full C} (v : F ⟶ G) (T : Full C) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L), Mono i →
    ∀ (p : tensor G K ⟶ T) (q : tensor F L ⟶ T),
      tensorMap v (𝟙 K) ≫ p = tensorMap (𝟙 F) i ≫ q →
      ∃ u : tensor G L ⟶ T, tensorMap (𝟙 G) i ≫ u = p ∧ tensorMap v (𝟙 L) ≫ u = q

/-- Injective fibrancy and the Segal test on all cores. -/
def Local (T : Full (theta n)) : Prop :=
  (∀ {F G : Full (theta n)} (i : F ⟶ G), Mono i → (∀ x, Weak (i.app x)) →
    ∀ p : F ⟶ T, ∃ q : G ⟶ T, i ≫ q = p) ∧
  ∀ (z : Shape (theta n)) (A : Pieces z), Core A → Extends (toTop A) T

/-- The restriction between the two represented mapping spaces is a
trivial fibration and a homotopy equivalence. Its geometric realization
is a homotopy equivalence with contractible point fibres. -/
def Geometric {F G : Full C} (v : F ⟶ G) (T : Full C) : Prop :=
  ∃ (X Y : SSet.{0}) (r : X ⟶ Y)
    (p : ∀ K : SSet.{0}, (K ⟶ X) ≃ (tensor G K ⟶ T))
    (q : ∀ K : SSet.{0}, (K ⟶ Y) ≃ (tensor F K ⟶ T)),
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

open Theta.Site (SetPre NatMap yo)
open Theta.GlobularTest (Free Parallel Positive)
open Theta.NerveStep (copies)
open Theta (GlobeFaces Support)

abbrev Site4 := theta 4
abbrev D₀ : Site4.Obj := Site4.pt
abbrev D₁ : Site4.Obj := (⟨1,fun _ => (theta 3).pt⟩ : Theta.Shape (theta 3))
abbrev edge : (theta 3).Obj := (⟨1,fun _ => (theta 2).pt⟩ : Theta.Shape (theta 2))
abbrev line (m : ℕ) : Theta.Shape (theta 3) := ⟨m,fun _ => edge⟩
abbrev D₂ : Site4.Obj := line 1
abbrev D₃ : Site4.Obj :=
  (⟨1,fun _ => (⟨1,fun _ => (⟨1,fun _ => (theta 1).pt⟩ : Theta.Shape (theta 1))⟩ :
    Theta.Shape (theta 2))⟩ : Theta.Shape (theta 3))

/-- Read the product of the three columns and its middle factor. -/
def total : Theta.Hom (line 1) (line 3) :=
  ⟨⟨fun i _ => 3*i,fun i h => show 3*i ≤ 3 from Nat.mul_le_mul_left 3 (show i ≤ 1 from h),
    fun _ _ _ _ h => Nat.mul_le_mul_left 3 h⟩,fun _ _ _ => (theta 3).unit edge⟩

def middle : Theta.Hom (line 1) (line 3) :=
  ⟨⟨fun i _ => i+1,fun _ h => Nat.le_trans (Nat.succ_le_succ h) (show 2 ≤ 3 by decide),
    fun _ _ _ _ h => Nat.succ_le_succ h⟩,fun _ _ _ => (theta 3).unit edge⟩

/-- At least one box occurs. If the middle factor of any horizontal
triple is an identity on a path, that path is a vertex. -/
def Wires {O L H : SetPre Site4} (l : NatMap O L) (m : NatMap L H) (p : H.obj D₂) :=
  (¬ ∃ t, m.app t = p) ∧
    ∀ u : H.obj (line 3), H.res (x := D₂) total u = p →
      ∀ t, m.app t = H.res (x := D₂) middle u → ∃ b, l.app b = t

/-- A set-valued nerve as an ordinary Mathlib presheaf. -/
def ordinary (A : SetPre Site4) : (Shape Site4)ᵒᵖ ⥤ Type where
  obj x := A.obj x.unop
  map f := ↾fun a => A.res f.unop a
  map_id x := by apply ConcreteCategory.hom_ext; exact fun a => A.ident a
  map_comp f g := by apply ConcreteCategory.hom_ext; exact fun a => (A.comp g.unop f.unop a).symm

abbrev nerve (A : SetPre Site4) : Full Site4 := ordinary A ⋙ discrete

variable {A B : SetPre Site4} {y z : Site4.Obj} {I : Type} {S : Support Site4}

def onSets (l : NatMap A B) : ordinary A ⟶ ordinary B where
  app x := ↾fun a => l.app (x := x.unop) a
  naturality _ _ f := by apply ConcreteCategory.hom_ext; exact fun a => l.natural f.unop a

abbrev onNerve (l : NatMap A B) : nerve A ⟶ nerve B :=
  Functor.whiskerRight (onSets l) discrete

abbrev Rim (z : Site4.Obj) := Theta.Site.Part (yo (C := Site4) z)

/-- The pointwise indexed sum is a categorical coproduct in simplicial presheaves. -/
def Coproduct (I : Type) (A : SetPre Site4) : Prop :=
  Nonempty (Limits.IsColimit (Limits.Cofan.mk (nerve (copies I A))
    (fun i : I => onNerve (A := A) (B := copies I A) ⟨fun p => ⟨i,p⟩,fun _ _ => rfl⟩)))

/-- Disjoint copies retain the generator index even when faces coincide. -/
def inclusion (I : Type) (P : Rim z) : NatMap (copies I P.asPre) (copies I (yo z)) :=
  ⟨fun q => ⟨q.1,q.2.val⟩,fun _ _ => rfl⟩

def names (t : I → B.obj z) : NatMap (copies I (yo z)) B where
  app q := B.res q.2 (t q.1)
  natural f q := (B.comp f q.2 (t q.1)).symm

def Faces (d : GlobeFaces S y z) (a : I → Bool → A.obj y)
    {P : Rim z} (v : NatMap (copies I P.asPre) A) : Prop :=
  ∀ i e, ∃ h : P.has (d.face e), v.app (x := y) ⟨i,d.face e,h⟩ = a i e

/-- Every pushout of the indicated boundary and labelling maps has the
unique comparison fixed by the lower skeleton and the generating cells.
It is monic and gives a trivial fibration of represented mapping spaces. -/
def Stage (d : GlobeFaces S y z) (a : I → Bool → A.obj y) : Prop :=
  (∃ B, ∃ l : NatMap A B, ∃ t : I → B.obj z, Free d l t a) ∧
  ∃ P : Rim z,
    (∀ {x} (f : Site4.hom x z), P.has f ↔ ¬ active 4 f) ∧
    Coproduct I P.asPre ∧ Coproduct I (yo z) ∧ Mono (onNerve (inclusion I P)) ∧
    (∃! v : NatMap (copies I P.asPre) A, Faces d a v) ∧
    ∀ v : NatMap (copies I P.asPre) A, Faces d a v →
      let b := onNerve (inclusion I P)
      let w := onNerve v
      (∃ (U : Full Site4) (i : nerve (copies I (yo z)) ⟶ U) (j : nerve A ⟶ U),
        IsPushout b w i j) ∧
      ∀ {B} (l : NatMap A B) (t : I → B.obj z), Free d l t a →
        ∀ {U : Full Site4} {i : nerve (copies I (yo z)) ⟶ U} {j : nerve A ⟶ U},
          IsPushout b w i j →
          ∃ f : U ⟶ nerve B, i ≫ f = onNerve (names t) ∧ j ≫ f = onNerve l ∧
            (∀ g : U ⟶ nerve B, i ≫ g = onNerve (names t) → j ≫ g = onNerve l → g = f) ∧
            Mono f ∧ ∀ T : Full Site4, Local T → Extends f T ∧ Geometric f T

/-- All globular restrictions, including composites, factor through
globes of dimension at most d. -/
def Within (S : Support Site4) (X : SetPre Site4) {x} (a : X.obj x) (d : ℕ) : Prop :=
  ∀ {g} (f : Site4.hom g x), S.globe g →
    ∃ y, S.globe y ∧ S.size y ≤ d ∧
      ∃ (p : Site4.hom g y) (b : X.obj y), X.res p b = X.res f a

def Skeleton (S : Support Site4) (A B : SetPre Site4)
    (m : ∀ {x}, A.obj x → B.obj x) (d : ℕ) : Prop :=
  ∀ {x} (a : B.obj x), Within S B a d ↔ ∃! b : A.obj x, m b = a

/-- Theorem 1.3 at the three successive stages, allowing arbitrary free
lower models and repeated or equal faces. -/
theorem theorem_1_3 :
    ∃ (S : Support Site4) (d : GlobeFaces S D₀ D₁)
      (e : GlobeFaces S D₁ D₂) (g : GlobeFaces S D₂ D₃),
      S.size D₀ = 0 ∧ S.size D₁ = 1 ∧ S.size D₂ = 2 ∧ S.size D₃ = 3 ∧
      (∀ x, S.globe x ↔ globe 4 x) ∧
      (∀ {x y} (f : Site4.hom x y), (S.active f ↔ active 4 f) ∧ (S.inert f ↔ inert 4 f)) ∧
      ∀ (O E : Type) (a : E → Bool → O),
        Stage (A := Theta.Site.discrete Site4 O) d a ∧
        ∀ {L} {l : NatMap (Theta.Site.discrete Site4 O) L} {t : E → L.obj D₁}, Free d l t a →
          ∀ (I : Type) (b : I → Bool → L.obj D₁), Positive d l b →
            Stage e b ∧
            ∀ {H} {m : NatMap L H} {s : I → H.obj D₂}, Free e m s b →
              ∀ (J : Type) (c : J → Bool → H.obj D₂),
                Parallel e c → (∀ i k, Wires l m (c i k)) →
                Stage g c ∧
                ∀ {T} {k : NatMap H T} {u : J → T.obj D₃}, Free g k u c →
                  Skeleton S (Theta.Site.discrete Site4 O) T (fun a => k.app (m.app (l.app a))) 0 ∧
                  Skeleton S L T (fun a => k.app (m.app a)) 1 ∧
                  Skeleton S H T k.app 2 ∧
                  ∀ {x} (a : T.obj x), Within S T a 3 := by
  sorry

end
end WeakUnits.Geometry.AttachmentSpace
