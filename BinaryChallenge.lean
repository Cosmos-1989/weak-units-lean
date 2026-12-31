module
public import Std

@[expose] public section

/-! # The binary inclusion on the pure positive site
The site is constructed from ordered trees. An auxiliary terminal object
makes its set-valued and space-valued presheaves instances of the same
interface. The comparison tests all inclusions of simplicial parameters. -/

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
/-- The right lifting property against all inclusions of simplicial subsets. -/
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
/-- Postcompose a simplicial map. -/
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- All simplices of X. -/
def full (X : Simp) : Sub X where
  has _ := True
  stable _ _ _ := trivial
/-- Precompose a partial map with a map carrying the new domain into the old one. -/
def PartialMap.pull (f : PartialMap A K) (g : Map Y X)
    (h : ∀ {m} (y : Y.obj m), U.has y → A.has (g.app y)) : PartialMap U K where
  val y e := f.val (g.app y) (h y e)
  natural b y hy := by
    have step (z) (hz : A.has z) (e : z = X.act b (g.app y)) :
        f.val z hz = K.act b (f.val (g.app y) (h y hy)) := by
      subst z
      exact f.natural b _ _
    exact step _ (h _ (U.stable b hy)) (g.natural b y)
variable {Z : Simp}
/-- Two partial maps coincide if their values do. -/
theorem PartialMap.ext {f g : PartialMap A Z}
    (e : ∀ {m} (x : X.obj m) (h : A.has x), f.val x h = g.val x h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun m => funext fun x => funext (@e m x)
  rfl
namespace Graph
/-- The unique map to the ordinal [0]. -/
def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end Graph
/-- The representable simplicial set Δ[n]. -/
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
end WeakUnits.Pasting

/- The vertical lifting condition used to present injective fibrancy. -/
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
/-- Every subpresheaf lies in the whole presheaf. -/
theorem top (A : Part X) : Below A (full X) := fun _ _ => trivial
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
variable {Y₀ : Pasting.Simp} {V : Pasting.Sub Y₀}
/-- Maps from a fixed simplicial subset into each value of T. -/
def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C where
  obj x := Pasting.PartialMap V (T.obj x)
  res f s := s.post (T.act f)
  ident _ := Pasting.PartialMap.ext fun _ _ => T.ident _
  comp f g _ := Pasting.PartialMap.ext fun _ _ => T.comp f g _

open Pasting (Arrow Simp Map PartialMap Sub simplex)
variable {m n : Nat}
/-- The simplicial map of standard simplices induced by an ordinal map. -/
def simplexMap (f : Arrow m n) : Map (simplex m) (simplex n) :=
  ⟨fun g => g.comp f,fun _ _ => rfl⟩

/-- Change the simplex parameter by precomposition. -/
def changeParameter (T : Pre C) (f : Arrow m n) :
    NatMap (power T (Pasting.full (simplex n))) (power T (Pasting.full (simplex m))) :=
  ⟨fun t => PartialMap.pull t (simplexMap f) (fun _ _ => trivial),fun _ _ => rfl⟩

/-- The simplicial set of labellings of A with values in T. -/
def mapping (A : Part X) (T : Pre C) : Simp where
  obj n := Label A (power T (Pasting.full (simplex n)))
  act f t := t.post (changeParameter T f)
  ident _ := rfl
  comp _ _ _ := rfl

/-- Restrict labellings along the specified inclusion. -/
def restrictMap (T : Pre C) (h : Below A B) : Map (mapping B T) (mapping A T) :=
  ⟨fun t => Label.restr t h,fun _ _ => rfl⟩
/-- The pointwise union of two subpresheaves. -/
def Part.union (A B : Part X) : Part X where
  has x := A.has x ∨ B.has x
  stable f _ h := h.imp (fun k => A.stable f k) (fun k => B.stable f k)
end WeakUnits.Theta.Site

/- Wreath products and maps positive in every direction. -/
namespace WeakUnits.Theta
open Pasting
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
namespace Augmented
/-- The site API asks for a terminal object. There are no arrows from
the new terminal object to a shape. Set and space valued presheaves on
the original site will take the empty value there. -/
def Arr (W : Wide C) : Option C.Obj → Option C.Obj → Type
  | _, none => Unit
  | none, some _ => Empty
  | some x, some y => {f : C.hom x y // W.has f}

/-- Identity maps after adjoining a terminal object. -/
def unit (W : Wide C) : ∀ x, Arr W x x
  | none => ()
  | some x => ⟨_,W.unit x⟩

/-- Composition in the category with a new terminal object. -/
def mul (W : Wide C) : ∀ {x y z}, Arr W x y → Arr W y z → Arr W x z
  | _, _, none, _, _ => ()
  | _, none, some _, _, f => nomatch f
  | none, some _, some _, f, _ => nomatch f
  | some _, some _, some _, f, g => ⟨_,W.comp f.property g.property⟩

/-- The wide subcategory with one additional terminal object. -/
def cat (W : Wide C) : Cat where
  Obj := Option C.Obj
  hom := Arr W
  unit := unit W
  mul := mul W
  left := by
    rintro (_|a) (_|b) f
    · rfl
    · cases f
    · rfl
    exact Subtype.ext (C.left f.val)
  right := by
    rintro (_|a) (_|b) f
    · rfl
    · cases f
    · rfl
    exact Subtype.ext (C.right f.val)
  assoc := by
    intro a b c d f g h
    cases d with
    | none => rfl
    | some d =>
      cases c with
      | none => cases h
      | some c =>
        cases b with
        | none => cases g
        | some b =>
          cases a with
          | none => cases f
          | some a => exact Subtype.ext (C.assoc f.val g.val h.val)
  pt := none
  last _ := ()
  unique _ := rfl
end Augmented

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
open Site Rect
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

/-- The positive or specified subcategory on pure shapes with an added terminal object. -/
abbrev restricted (n : Nat) (w : Wide (theta n)) := Augmented.cat (trees n w).arrows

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

/-- The type of pure shapes. -/
abbrev Tree (n : Nat) := {x : (theta n).Obj // Pure n x}

/-- The globes together with the extra object. -/
def ball (n : Nat) : Option (Tree n) → Prop
  | none => True
  | some x => globe n x.val

/-- The lower-dimensional shapes together with the extra object. -/
def bottom (n : Nat) : Option (Tree n) → Prop
  | none => True
  | some x => lower n x.val

/-- Inertness on the category of pure shapes with its extra object. -/
def intervalOn (n : Nat) (w : Wide (theta n)) : ∀ {x y}, (restricted n w).hom x y → Prop
  | none, none, _ => True
  | some _, none, _ => False
  | none, some _, _ => False
  | some _, some _, f => inert n f.val

namespace On
variable (w : Wide (theta n))
/-- The subpresheaf of maps factoring through an arrow satisfying the predicate. -/
def through (z : (restricted n w).Obj) (P : ∀ {b}, (restricted n w).hom b z → Prop) :
    Part (yo (C := restricted n w) z) where
  has {a} f := ∃ b, ∃ g : (restricted n w).hom a b, ∃ i : (restricted n w).hom b z, P i ∧ (restricted n w).mul g i = f
  stable := by
    rintro a b h _ ⟨v,g,i,q,rfl⟩
    exact ⟨v,(restricted n w).mul h g,i,q,(restricted n w).assoc h g i⟩

/-- The Segal core generated by the inert globes. -/
def faces (z : (restricted n w).Obj) :=
  through w z fun {a} i => ball n a ∧ intervalOn n w i

/-- All sections factoring through a lower-dimensional shape or the extra object. -/
def below (z : (restricted n w).Obj) :=
  through w z fun {a} _ => bottom n a

/-- The union of the Segal core and the lower part. -/
def regionAt (z : (restricted n w).Obj) := (faces w z).union (below w z)
end On

/-- A shape for binary composition is pure. -/
theorem pair_pure (n : Nat) (i : Fin n) : Pure n (pair n i) := by
  sorry

open Pasting (TrivialFibration)
namespace On

/-- Restriction to each Segal core induces a trivial fibration of mapping spaces. -/
def passes (w : Wide (theta n)) (T : Pre (restricted n w)) :=
  ∀ z, TrivialFibration (restrictMap T (top (faces w z)))

/-- For a binary shape the nonactive sections are precisely the core and lower-dimensional sections. -/
theorem sections (i : Fin n) (z : Tree n) (e : z.val = pair n i) (x : Tree n) :
    ∀ f : (restricted n (positive n)).hom (some x) (some z),
      ¬ active n f.val ↔
        (faces (positive n) (some z)).has (x := some x) f ∨ lower n x.val := by
  sorry

/-- In a fibrant Segal target one can extend from the core and lower sections with contractible choices. -/
theorem lemma_12_2 (i : Fin n) :
    ∃ z : Tree n, z.val = pair n i ∧
      ∀ T : Pre (restricted n (positive n)), InjectiveFibrant T → passes (positive n) T →
        TrivialFibration (restrictMap T (top (regionAt (positive n) (some z)))) := by
  sorry

/-- The classification of nonactive sections and the lifting conclusion for binary products of four-cells. -/
theorem dimension_four (i : Fin 4) (z : Tree 4) (e : z.val = pair 4 i)
    (Y : Pre (restricted 4 (positive 4))) (h : InjectiveFibrant Y) (s : passes (positive 4) Y) :
    (∀ x : Tree 4, ∀ f : (restricted 4 (positive 4)).hom (some x) (some z),
      ¬ active 4 f.val ↔
        (faces (positive 4) (some z)).has (x := some x) f ∨ lower 4 x.val) ∧
    TrivialFibration (restrictMap Y (top (regionAt (positive 4) (some z)))) :=
  by sorry

end On
end
end WeakUnits.Theta.Positive.PureSite.Direct
