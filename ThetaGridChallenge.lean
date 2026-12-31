module
public import Std

@[expose] public section

/-!
# The two complete models with 0-truncated top fibres

The comparison used in Theorem 1.2 and the last section of the paper.
A Θₙ-space is tested on every union of inert globes in a representable
and on each suspension of the horizontal simplex category. In the
iterated model one applies the Segal and completeness tests to rows.
In both descriptions, repeatedly taking the fibres over two objects
must leave spaces equivalent to discrete sets. See `theta_grid` below.
-/

/-! ## Relative categories and zigzags over a fixed index -/
namespace WeakUnits.Ordinary
universe u v w z

/-- An ordinary category with products of arrows written in execution order. -/ structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)

/-- An ordinary functor preserving identities and composition. -/
structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)
/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop

/-- A functor preserving the arrows to invert. -/
structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}}

/-- The identity relative functor. -/ def RelFun.identity (C : Relative) : RelFun C C where
  obj := id
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w

/-- Composition of relative functors in execution order. -/
def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one x := by rw [F.one,G.one]
  mul f g := by rw [F.mul,G.mul]
  weak f h := G.weak _ (F.weak f h)
end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section

/-- A strict natural transformation, objectwise a weak equivalence. -/
structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)
end
end WeakUnits.Ordinary

/-! ## Simplicial sets, presheaves and the Kan test -/

namespace WeakUnits.Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/ structure Arrow (m n : Nat) where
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
/-- Image of the initial vertex. -/ def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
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
/-- A collection of simplices closed under all simplicial operators. -/ structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
/-- Inclusion of simplicial subsets. -/ def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- A simplicial map defined on a specified subset. -/ structure PartialMap (A : Sub X) (Z : Simp) where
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
/-- Restrict to the smaller simplicial subset. -/ def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- Postcompose a simplicial map. -/ def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- The identity simplicial map. -/ def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
/-- A constant simplex of the interval. -/ def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
open Cylinder (const)
/-- A simplicial homotopy from a to b parametrized by Δ[1]. -/ structure Homotopy (a b : Map X Y) where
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
/-- Existence of a two-sided inverse up to chains of homotopies. -/ def HEquiv (a : Map X Y) := ∃ g : Map Y X,
  Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
/-- Equality of ordinal maps is determined by their vertex values. -/
theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
/-- The map selecting one vertex of an ordinal. -/ def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The constant simplicial set on D. -/ def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl
/-- The representable simplicial set Δ[n]. -/ def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
end WeakUnits.Pasting
namespace WeakUnits.Theta
open WeakUnits.Pasting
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
/-- A contravariant diagram of simplicial sets on the category of shapes. -/
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
/-- A natural transformation of simplicial presheaves. -/ structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)

/-- Cartesian product of simplicial sets. -/ def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
/-- The identity transformation of a presheaf. -/
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
/-- Composition of presheaf maps. -/ def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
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
end WeakUnits.Theta

namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z A B : Simp} {U V : Sub K} {n : Nat}
namespace Track
/-- The simplicial cylinder on K. -/ abbrev slab (K : Simp) := times K (simplex 1)

/-- The cylinder on the subobject inside the whole cylinder. -/ def line (U : Sub K) : Sub (slab K) where
  has t := U.has t.1
  stable u _ h := U.stable u h
/-- Restrict a homotopy to one end of the cylinder. -/ def along (p : PartialMap (line U) X) (i : Fin 2) : PartialMap U X :=
  ⟨fun x h => p.val (x,const i _) h,fun u x h => p.natural u (x,const i _) h⟩
/-- Taking cylinders preserves inclusions. -/
theorem mono (u : Below U V) : Below (line U) (line V) := fun t h => u t.1 h
end Track
open Track
namespace PathObject
/-- Extend a homotopy from U to V while fixing a specified end on V. -/ def ExtendAt (X : Simp) (i : Fin 2) (u : Below U V) :=
  ∀ (a : PartialMap (line U) X) (b : PartialMap V X), along a i = b.restr u →
    ∃ d : PartialMap (line V) X, d.restr (mono u) = a ∧ along d i = b
end PathObject
open PathObject
/-- The simplicial mapping space with n-simplices the maps out of X × Δ[n]. -/ def functions (X Y : Simp) : Simp where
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

/-- Restriction of a mapping space along the domain map. -/ def pre (a : Map X Y) (A) := change a (identity A)
end Functions
/-- Homotopy extension from either end of a cylinder, for all inclusions. -/
def CylinderKan (X : Simp) : Prop :=
  ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u

/-- Weak equivalences are detected by mapping into Kan complexes. -/
def WeakMap (f : Map X Y) : Prop :=
  ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)
/-- A path of vertices, allowing either orientation. -/
inductive ConnectedBy (X : Simp) : X.obj 0 → X.obj 0 → Prop
  | edge (z : X.obj 1) : ConnectedBy X (X.act (Cylinder.const 0 0) z) (X.act (Cylinder.const 1 0) z)
  | rev {x y} : ConnectedBy X x y → ConnectedBy X y x
  | join {x y z} : ConnectedBy X x y → ConnectedBy X y z → ConnectedBy X x z

/-- The image meets the component of the given vertex. -/
def Meets (d : Map X Y) (y : Y.obj 0) : Prop := ∃ x, ConnectedBy Y (d.app x) y

/-- Every family whose vertices lie in identity components is homotopic
to the family of identities at its sources. -/
def IdentityFamilies (d : Map X Y) (r : Map Y X) : Prop :=
  ∀ {Z : Simp} (g : Map Z Y), (∀ z : Z.obj 0, Meets d (g.app z)) →
    Homotopic ((g.thenMap r).thenMap d) g
/-! ## Strings, indexing categories and rectangular presheaves -/
variable {r : Nat}

/-- Vertex and edge spaces of a string with the two incidence maps for each edge. -/
structure StringDiagram (r : Nat) where
  points : Simp
  edge : Fin r → Simp
  src : ∀ i, Map (edge i) points
  dst : ∀ i, Map (edge i) points

namespace StringDiagram
variable {P Q R : StringDiagram r}

/-- An n-simplex in the space of composable strings, including its vertices. -/
structure Entry (P : StringDiagram r) (n : Nat) where
  vertex : Fin (r+1) → P.points.obj n
  column : ∀ i, (P.edge i).obj n
  left : ∀ i, (P.src i).app (column i) = vertex i.castSucc
  right : ∀ i, (P.dst i).app (column i) = vertex i.succ

/-- A compatible string is determined by its vertices and edges. -/
theorem Entry.ext {a b : Entry P n} (h : ∀ i, a.vertex i = b.vertex i)
    (k : ∀ i, a.column i = b.column i) : a = b := by
  cases a
  cases b
  cases funext h
  cases funext k
  rfl

/-- The simplicial limit of the incidence diagram. -/ def strings (P : StringDiagram r) : Simp where
  obj := P.Entry
  act u t :=
    { vertex i := P.points.act u (t.vertex i)
      column i := (P.edge i).act u (t.column i)
      left i := ((P.src i).natural u _).trans (congrArg (P.points.act u) (t.left i))
      right i := ((P.dst i).natural u _).trans (congrArg (P.points.act u) (t.right i)) }
  ident _ := Entry.ext (fun _ => P.points.ident _) (fun i => (P.edge i).ident _)
  comp u v _ := Entry.ext (fun _ => P.points.comp u v _) (fun i => (P.edge i).comp u v _)
end StringDiagram
end WeakUnits.Pasting

namespace WeakUnits.Pasting.Graph
variable {m : Nat}
/-- The unique map to the ordinal [0]. -/ def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end WeakUnits.Pasting.Graph

/-! ## The wreath categories and their suspensions -/

namespace WeakUnits.Theta
open Pasting
/-- A string of suspensions labelled by objects of the inner category. -/ structure Shape (C : Cat) where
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
namespace Collapse.Wreath
/-- A one-slot string labelled by the given object. -/ def susp (x : C.Obj) : Shape C := ⟨1,fun _ => x⟩
end Collapse.Wreath
namespace Strings
open Collapse.Wreath
variable {x y z : C.Obj}
/-- The empty string, or object globe. -/ abbrev pt (C : Cat) := horizontal C 0

/-- The point selecting vertex i of a string. -/ def vertex (X : Shape C) (i : Nat) (hi : i ≤ X.len) : Hom (pt C) X :=
  ⟨⟨fun _ _ => i,fun _ _ => hi,fun _ _ _ _ _ => Nat.le_refl _⟩,fun j => Fin.elim0 j⟩

/-- A map out of the point is determined by its vertex. -/
theorem point_one {p q : Hom (pt C) X} (h : p.outer.first = q.outer.first) : p = q := by
  refine Hom.ext (Arrow.ext ?_) (fun i => Fin.elim0 i)
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h
/-- The initial endpoint of a suspension. -/ def source (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 0 (Nat.zero_le _)
/-- The final endpoint of a suspension. -/ def target (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 1 (Nat.le_refl _)

/-- Suspend an arrow while fixing both endpoints. -/
def up (f : C.hom x y) : Hom (susp x) (susp y) := ⟨Arrow.ident 1,fun _ _ _ => f⟩

/-- Suspension preserves identity maps. -/
theorem up_unit (x : C.Obj) : up (C.unit x) = unit (susp x) := by
  refine Hom.ext rfl ?_
  intro i j h _
  obtain rfl := cross_id h
  rfl

/-- Suspension preserves compositions. -/ theorem up_mul (f : C.hom x y) (g : C.hom y z) :
    mul (up f) (up g) = up (C.mul f g) := by
  refine Hom.ext rfl ?_
  intro i j h k
  obtain rfl := cross_id k
  exact component (up f) (up g) i i i (self i) (self i) h
end Strings
end WeakUnits.Theta

/-! ## Restriction on a union of representable subobjects -/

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
/-- Apply a natural map to each label. -/ def post (a : Label A K) (p : NatMap K L) : Label A L where
  val x h := p.app (a.val x h)
  natural f x h := by rw [a.natural,p.natural]
/-- Restrict a labelling to a smaller domain. -/ def restr (b : Label B K) (h : Below A B) : Label A K where
  val x e := b.val x (h x e)
  natural f x e := b.natural f _ (h x e)
end Label
/-- Restricting on the horizontal side gives the diagonal filler condition. -/
def Lifts (p : NatMap K L) (h : Below A B) : Prop :=
  ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b
variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}
/-- Maps from a fixed simplicial subset into each value of T. -/ def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C where
  obj x := Pasting.PartialMap V (T.obj x)
  res f s := s.post (T.act f)
  ident _ := Pasting.PartialMap.ext fun _ _ => T.ident _
  comp f g _ := Pasting.PartialMap.ext fun _ _ => T.comp f g _
/-- Restrict the simplicial parameter of a family. -/
def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) where
  app s := Pasting.PartialMap.restr s u
  natural _ _ := rfl
/-- The inclusion A ⊆ B induces a trivial fibration on maps into T. -/ def Exact (T : Pre C) (A B : Part X) : Prop :=
  ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h
end WeakUnits.Theta.Site

namespace WeakUnits.Theta
open Pasting (Arrow)
variable {n : Nat}
namespace Strings
/-- The ordinal map with prescribed initial and final vertices. -/
def endpoints (i j : Nat) (h : i ≤ j) (k : j ≤ n) : Arrow 1 n where
  atV a _ := if a = 0 then i else j
  bound _ _ := by split; exact Nat.le_trans h k; exact k
  mono a b _ _ e := by
    split <;> split
    · exact Nat.le_refl _
    · exact h
    · rename_i ha hb
      exact False.elim (ha (Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq hb))))
    · exact Nat.le_refl _
end Strings
end WeakUnits.Theta

/-! ## Complete Θₙ-spaces with 0-truncated top fibres -/

namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}

/-- The globes and the inert arrows in a category of shapes. -/ structure Cells (C : Cat) where
  disk : C.Obj → Prop
  inert : ∀ {x y}, C.hom x y → Prop

/-- In a wreath product globes are points or suspended globes. Inert maps include consecutive slots by inner inert maps. -/
def step (s : Cells C) : Cells (wreath C) where
  disk x := x.len ≤ 1 ∧ ∀ i, s.disk (x.slot i)
  inert f := (∀ i h, f.outer.atV i h = f.outer.first + i) ∧
    ∀ i j h, s.inert (f.inner i j h)

/-- The recursive globes and inert arrows of Θₙ. -/ def cells : (n : Nat) → Cells (theta n) :=
  Nat.rec (motive := fun n => Cells (theta n)) ⟨fun _ => True,fun _ => True⟩
    (fun _ s => step s)

/-- The union of the images of all inert maps from globes. -/
def Core (z : (theta n).Obj) (A : Part (yo z)) : Prop :=
  ∀ {x} (f : (theta n).hom x z), A.has f ↔
    ∃ y, ∃ a : (theta n).hom x y, ∃ b : (theta n).hom y z,
      (cells n).disk y ∧ (cells n).inert b ∧ (theta n).mul a b = f

/-- Injective fibrancy and the Segal condition tested by every core inclusion. -/ def Segal (T : Pre (theta n)) : Prop :=
  InjectiveFor WeakMap T ∧ ∀ z A, Core z A → Exact T A (full _)
open Strings Collapse.Wreath
variable {X : Pre (wreath C)} {m : Nat}

/-- The edge from i to the last vertex. -/ def axisLast (i j : Nat) (h : i ≤ j) : Arrow 1 j := endpoints i j h (Nat.le_refl j)

/-- Apply an ordinal operator on the horizontal axis. -/ def face (X : Pre (wreath C)) (f : Arrow m n) :
    Map (X.obj (horizontal C n)) (X.obj (horizontal C m)) :=
  X.act (lift (horizontal C m) f)

/-- Degeneracies form a union of components up to homotopy.
The middle edge of a two-out-of-six diagram belongs to that union. -/
def Axis (X : Pre (wreath C)) : Prop :=
  let d := face X (Graph.collapse 1)
  IdentityFamilies d (face X (Arrow.pick (0 : Fin 2))) ∧
  ∀ t : (X.obj (horizontal C 3)).obj 0,
    Meets d ((face X (endpoints 0 2 (Nat.le.step (Nat.le_succ 0)) (Nat.le_succ _))).app t) →
    Meets d ((face X (axisLast 1 3 (Nat.le.step (Nat.le_succ _)))).app t) →
    Meets d ((face X (endpoints 1 2 (Nat.le_succ _) (Nat.le_succ _))).app t)

/-- Restriction of a presheaf along suspension. -/ def inner (X : Pre (wreath C)) : Pre C where
  obj x := X.obj (susp x)
  act f := X.act (up f)
  ident {x _} t := by rw [up_unit]; exact X.ident t
  comp f g t := (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (up_mul f g))

/-- Horizontal completeness in every successively suspended direction. -/ def Axes : (n : Nat) → Pre (theta n) → Prop
  | 0, _ => True
  | n+1, T => Axis (C := theta n) T ∧ Axes n (inner T)
/-- Vertices of the object space. -/ abbrev Objects (X : Pre (wreath C)) := (X.obj (pt C)).obj 0

/-- The simplicial fibre on a suspension with both endpoints fixed. -/
def fibre (X : Pre (wreath C)) (a b : Objects X) (x : C.Obj) : Simp where
  obj m := {v : (X.obj (susp x)).obj m //
    (X.act (source x)).app v = (X.obj (pt C)).act (Graph.collapse m) a ∧
    (X.act (target x)).app v = (X.obj (pt C)).act (Graph.collapse m) b}
  act u v := ⟨(X.obj (susp x)).act u v.val,
    ((X.act (source x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.1).trans ((X.obj (pt C)).comp u _ a)),
    ((X.act (target x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.2).trans ((X.obj (pt C)).comp u _ b))⟩
  ident v := Subtype.ext ((X.obj (susp x)).ident v.val)
  comp u w v := Subtype.ext ((X.obj (susp x)).comp u w v.val)

/-- Restriction along a suspended map leaves both endpoints fixed. -/
theorem fixed {x y : C.Obj} (X : Pre (wreath C)) (f : C.hom x y) (i : Nat) (h : i ≤ 1)
    (t : (X.obj (susp y)).obj m) :
    (X.act (vertex (susp x) i h)).app ((X.act (up f)).app t) =
      (X.act (vertex (susp y) i h)).app t :=
  (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (point_one rfl))

/-- The hom presheaf between the chosen objects. -/ def hom (X : Pre (wreath C)) (a b : Objects X) : Pre C where
  obj := fibre X a b
  act f := {
    app := fun t => ⟨(X.act (up f)).app t.val,
      (fixed X f 0 (Nat.le_succ _) t.val).trans t.property.1,
      (fixed X f 1 (Nat.le_of_eq rfl) t.val).trans t.property.2⟩
    natural := fun u t => Subtype.ext ((X.act (up f)).natural u t.val) }
  ident t := Subtype.ext ((inner X).ident t.val)
  comp f g t := Subtype.ext ((inner X).comp f g t.val)

/-- Every iterated top hom is homotopy equivalent to a discrete space. -/ def Top : (n : Nat) → Pre (theta n) → Prop :=
  Nat.rec (motive := fun n => Pre (theta n) → Prop)
    (fun T => ∃ (D : Type) (p : Map (T.obj ()) (discrete D)), HEquiv p)
    (fun n recTop T => ∀ a b : Objects (C := theta n) T, recTop (hom T a b))

/-- Complete Segal Θₙ-spaces with 0-truncated top homs. -/ def Models (T : Pre (theta n)) : Prop := Segal T ∧ Axes n T ∧ Top n T

/-- The nerve of the groupoid with one arrow between each two objects. -/
def isoNerve : SetPre (theta 1) where
  obj t := Fin (t.len+1) → Fin 2
  res f c i := c ⟨f.outer.atV i.val (Nat.le_of_lt_succ i.isLt),
    Nat.lt_succ_of_le (f.outer.bound i.val (Nat.le_of_lt_succ i.isLt))⟩
  ident _ := rfl
  comp _ _ _ := rfl

/-- The subpresheaf consisting of the constant zero strings. -/ def start : Part isoNerve where
  has c := ∀ i, c i = Fin.castSucc (Fin.last 0)
  stable _ _ h := fun _ => h _

/-- Restriction to the strings with terminal inner shapes. -/ def horizontalSpace (X : Pre (wreath C)) : Pre (theta 1) where
  obj t := X.obj (horizontal C t.len)
  act f := X.act (x := horizontal C _) (y := horizontal C _)
    ⟨f.outer,fun _ _ _ => C.unit C.pt⟩
  ident {x _} t := by
    refine Eq.trans ?_ (X.ident (x := horizontal C x.len) t)
    exact congrArg (fun f => (X.act (x := horizontal C x.len) (y := horizontal C x.len) f).app t) (horizontal_ext rfl)
  comp {x y z _} f g t := by
    refine Eq.trans (X.comp _ _ t) ?_
    exact congrArg (fun h => (X.act (x := horizontal C x.len) (y := horizontal C z.len) h).app t)
      (horizontal_ext rfl)

/-- Evaluation at object zero of the walking isomorphism is a trivial fibration on maps. -/
def WalkingTest (X : Pre (wreath C)) :=
  Exact (horizontalSpace X) start (full isoNerve)

/-- Test the walking isomorphism horizontally and then on every successive hom. -/
def RezkHoms : (n : Nat) → Pre (theta n) → Prop :=
  Nat.rec (motive := fun n => Pre (theta n) → Prop)
    (fun _ => True)
    (fun n test T => WalkingTest (C := theta n) T ∧
      ∀ a b : Objects (C := theta n) T, test (hom T a b))

/-- Replacing the tests along suspensions by the walking isomorphism
in every hom presheaf gives exactly the same target. -/
theorem recursive_models (n : Nat) (T : Pre (theta n)) :
    (Segal T → (Axes n T ↔ RezkHoms n T)) ∧
      (Models T ↔ Segal T ∧ RezkHoms n T ∧ Top n T) := by sorry
end
end WeakUnits.Theta.Direct

namespace WeakUnits.Theta
open Pasting (Arrow)
namespace Positive.Rect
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
/-- The product of n copies of the simplex category, outer coordinate first. -/
def product : Nat → Cat :=
  Nat.rec base (fun _ C => delta C)
end Positive.Rect
end WeakUnits.Theta

/-! ## Complete n-fold Segal spaces with discrete top homotopy types -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Pasting (Arrow Simp Map HEquiv WeakMap StringDiagram)
variable {C : Cat} {x y : C.Obj} {a m n : Nat} {Y : Pre (delta C)}
noncomputable section
open Strings (endpoints)
/-- Fix the outer simplicial degree and vary the inner shape. -/ def row (Y : Pre (delta C)) (a : Nat) : Pre C where
  obj t := Y.obj (a,t)
  act {s t} f := Y.act (x := (a,s)) (y := (a,t)) (Arrow.ident a,f)
  ident {t _} z := Y.ident (x := (a,t)) z
  comp {s t r _} f g z :=
    Y.comp (x := (a,s)) (y := (a,t)) (z := (a,r)) (Arrow.ident a,f) (Arrow.ident a,g) z

/-- Apply an outer simplicial operator with the inner shape fixed. -/ def along (Y : Pre (delta C)) (t : C.Obj) (u : Arrow m n) :
    Map (Y.obj (n,t)) (Y.obj (m,t)) := Y.act (u,C.unit t)

/-- The incidence diagram of the outer spine at an inner shape. -/
def string (Y : Pre (delta C)) (a : Nat) (t : C.Obj) : StringDiagram a where
  points := Y.obj (0,t)
  edge _ := Y.obj (1,t)
  src _ := along Y t (Arrow.pick (⟨0,Nat.zero_lt_succ 1⟩ : Fin 2))
  dst _ := along Y t (Arrow.pick (⟨1,Nat.lt_succ_self 1⟩ : Fin 2))

/-- The equivalence must be the particular map restricting to vertices
and successive edges. -/
def Spines (Y : Pre (delta C)) : Prop :=
  ∀ a t, ∃ f : Map (Y.obj (a,t)) (string Y a t).strings, HEquiv f ∧
    ∀ {n} (z : (Y.obj (a,t)).obj n),
    (∀ i, (f.app z).vertex i = (along Y t (Arrow.pick i)).app z) ∧
    (∀ j, (f.app z).column j =
      (along Y t (endpoints j.val (j.val+1) (Nat.le.step Nat.le.refl) j.isLt)).app z)
open Pasting (Meets IdentityFamilies)

/-- The outer degeneracy from objects to identity arrows at the inner point. -/
def unit (Y : Pre (delta C)) := along Y C.pt (Pasting.Graph.collapse 1)
/-- The source of an outer arrow at the inner point. -/ def src (Y : Pre (delta C)) := (string Y 1 C.pt).src (Fin.last 0)

/-- The outer identity degeneracy covers a union of components up to
homotopy. The middle edge of a two-out-of-six diagram lies in it. -/
def Complete (Y : Pre (delta C)) : Prop :=
  IdentityFamilies (unit Y) (src Y) ∧
  ∀ t : (Y.obj (3,C.pt)).obj 0,
    Meets (unit Y) ((along Y C.pt (endpoints 0 2 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 3 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 2 (by decide) (by decide))).app t)

/-- Injective fibrancy, globularity, the Segal and completeness tests, and their recursive versions on every row. -/
def Iterated : (n : Nat) → Pre (product n) → Prop
  | 0, U => InjectiveFor WeakMap U
  | n+1, U => InjectiveFor WeakMap U ∧
      (∀ t, HEquiv (U.act (x := (0,t)) (y := (0,(product n).pt))
        (Arrow.ident 0,(product n).last t))) ∧
      Spines U ∧ Complete U ∧ ∀ a, Iterated n (row (C := product n) U a)
/-- A pair of vertices of the object space. -/ abbrev Pair (Y : Pre (delta C)) := Fin 2 → (Y.obj (0,C.pt)).obj 0

/-- Extend an object to the specified inner shape by degeneracy. -/
def objAt (Y : Pre (delta C)) (x : C.Obj) (v : (Y.obj (0,C.pt)).obj 0) :=
  ((row Y 0).act (C.last x)).app v

/-- Both faces are the constant simplices at the prescribed pair. -/
def Endpoints (Y : Pre (delta C)) (z : Pair Y) (x : C.Obj) (v : (Y.obj (1,x)).obj n) :=
  (fun i : Fin 2 => (along Y x (Arrow.pick i)).app v) =
  fun i => (Y.obj (0,x)).act (Pasting.Graph.collapse n) (objAt Y x (z i))

/-- The fibre of the arrow space over the two chosen objects. -/
def fixed (Y : Pre (delta C)) (z : Pair Y) (x : C.Obj) : Simp where
  obj n := {v : (Y.obj (1,x)).obj n // Endpoints Y z x v}
  act u v := ⟨(Y.obj (1,x)).act u v.val,funext fun i =>
    ((along Y x (Arrow.pick i)).natural u v.val).trans
      ((congrArg ((Y.obj (0,x)).act u) (congrFun v.property i)).trans
        ((Y.obj (0,x)).comp u (Pasting.Graph.collapse _) _))⟩
  ident v := Subtype.ext ((Y.obj (1,x)).ident v.val)
  comp u w v := Subtype.ext ((Y.obj (1,x)).comp u w v.val)

/-- Extending constant objects commutes with inner restriction. -/
theorem objAt_nat (f : C.hom x y) (v : (Y.obj (0,C.pt)).obj 0) :
    ((row Y 0).act f).app (objAt Y y v) = objAt Y x v :=
  ((row Y 0).comp f (C.last y) v).trans
    (congrArg (fun g => ((row Y 0).act (x := x) (y := C.pt) g).app v) (C.unique _))

/-- Taking an endpoint commutes with inner restriction. -/
theorem along_nat (f : C.hom x y) (i : Fin 2) (v : (Y.obj (1,y)).obj n) :
    (along Y x (Arrow.pick i)).app (((row Y 1).act f).app v) =
      ((row Y 0).act f).app ((along Y y (Arrow.pick i)).app v) := by
  refine (Y.comp (x := (0,x)) (y := (1,x)) (z := (1,y))
    (Arrow.pick i,C.unit x) (Arrow.ident 1,f) v).trans ?_
  refine Eq.trans ?_ (Y.comp (x := (0,x)) (y := (0,y)) (z := (1,y))
    (Arrow.ident 0,f) (Arrow.pick i,C.unit y) v).symm
  exact congrArg (fun u => (Y.act (x := (0,x)) (y := (1,y)) u).app v)
    (Prod.ext rfl ((C.left f).trans (C.right f).symm))

/-- The inner diagram of arrows with both endpoints fixed. -/ def hom (Y : Pre (delta C)) (z : Pair Y) : Pre C where
  obj x := fixed Y z x
  act {x _} f :=
    { app := fun v => ⟨((row Y 1).act f).app v.val,funext fun i =>
        (along_nat f i v.val).trans
          ((congrArg ((row Y 0).act f).app (congrFun v.property i)).trans
            ((((row Y 0).act f).natural (Pasting.Graph.collapse _) _).trans
              (congrArg ((Y.obj (0,x)).act (Pasting.Graph.collapse _)) (objAt_nat f _))))⟩
      natural := fun u v => Subtype.ext (((row Y 1).act f).natural u v.val) }
  ident v := Subtype.ext ((row Y 1).ident v.val)
  comp f g v := Subtype.ext ((row Y 1).comp f g v.val)

/-- All top homs obtained by iterating fixed endpoints are homotopy discrete. -/
def TopDiscrete : (n : Nat) → Pre (product n) → Prop :=
  Nat.rec (motive := fun n => Pre (product n) → Prop)
    (fun U => ∃ (D : Type) (p : Map (U.obj ()) (Pasting.discrete D)), HEquiv p)
    (fun n P U => ∀ z : Pair (C := product n) U, P (hom U z))
open Ordinary (Relative)

/-- The full relative category of presheaves satisfying P, with objectwise weak equivalences. -/
def category (P : Pre C → Prop) : Relative.{1,0} where
  Obj := {X : Pre C // P X}
  Hom X Y := Transform X.val Y.val
  one _ := Transform.id _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ t, WeakMap (f.val t)

/-- All transformations between the specified diagrams, with pointwise
weak equivalences of simplicial sets. -/
def models (n : Nat) :=
  category (C := product n) fun U => Iterated n U ∧ TopDiscrete n U

open Site
/-- The outer simplicial space at the inner point. -/ def outerSpace (Y : Pre (delta C)) : Pre (theta 1) where
  obj s := Y.obj (s.len,C.pt)
  act f := along Y C.pt f.outer
  ident {s _} x := Y.ident (x := (s.len,C.pt)) x
  comp {s t u _} f g x := by
    refine Eq.trans (Y.comp (x := (s.len,C.pt)) (y := (t.len,C.pt)) (z := (u.len,C.pt))
      (f.outer,C.unit C.pt) (g.outer,C.unit C.pt) x) ?_
    exact congrArg (fun a => (Y.act (x := (s.len,C.pt)) (y := (u.len,C.pt)) a).app x)
      (Prod.ext rfl (C.left _))

/-- Restriction to the vertex zero of the walking isomorphism on the
outer axis, with every inner index set to zero. -/
def Walk (Y : Pre (delta C)) :=
  Exact (outerSpace Y) Theta.Direct.start (full Theta.Direct.isoNerve)

/-- Repeat the same outer test in each row, retaining the spine
and globularity requirements. -/
def RezkGrid : (n : Nat) → Pre (product n) → Prop :=
  Nat.rec (motive := fun n => Pre (product n) → Prop)
    (fun U => InjectiveFor WeakMap U)
    (fun n test U => InjectiveFor WeakMap U ∧
      (∀ t, HEquiv (U.act (x := (0,t)) (y := (0,(product n).pt))
        (Arrow.ident 0,(product n).last t))) ∧
      Spines U ∧ Walk U ∧ ∀ a, test (row (C := product n) U a))

/-- The complete iterated model, including its morphisms and its
weak equivalences, is unchanged by the walking isomorphism tests. -/
theorem grid_models (n : Nat) :
    (∀ U, Iterated n U ↔ RezkGrid n U) ∧
    models n = category (C := product n) (fun U => RezkGrid n U ∧ TopDiscrete n U) := by sorry
end
end WeakUnits.Theta.Positive.Rect.Direct

namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun Change)
/-- A functor preserves and reflects weak equivalences. -/ def DetectsWeak {C D : Relative.{1,0}} (F : RelFun C D) : Prop :=
  ∀ {X Y} (f : C.Hom X Y), D.weak (F.map f) ↔ C.weak f
end WeakUnits.Tamsamani

namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}

open Positive Positive.Rect
open Ordinary (Relative RelFun Change)
open Tamsamani (DetectsWeak)

/-- The relative category presenting the weak n-categories in the paper. -/
def spaces (n : Nat) := Rect.Direct.category (C := theta n) Models

/-- The three changes of diagrams are strict and objectwise weak.
Both functors detect the designated weak equivalences. -/
theorem theta_grid (n : Nat) :
    ∃ (F : RelFun (spaces n) (Rect.Direct.models n))
      (G : RelFun (Rect.Direct.models n) (spaces n)),
      DetectsWeak F ∧ DetectsWeak G ∧
      Nonempty (Change (.identity _) (F.follow G)) ∧
      ∃ R : RelFun (Rect.Direct.models n) (Rect.Direct.models n),
        Nonempty (Change (.identity _) R) ∧ Nonempty (Change (G.follow F) R) := by sorry
end
end WeakUnits.Theta.Direct
