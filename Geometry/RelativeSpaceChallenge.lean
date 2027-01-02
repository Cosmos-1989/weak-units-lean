module
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible
@[expose] public section
/-! # Relative and natural comparison spaces in the attachment model -/
namespace WeakUnits.CutMaps

/-- A preorder, considered as a thin category. -/
structure Thin where
  Obj : Type
  le : Obj → Obj → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

/-- A functor between thin categories. -/
structure Map (X Y : Thin) where
  app : X.Obj → Y.Obj
  mono : ∀ {x y}, X.le x y → Y.le (app x) (app y)

variable {X Y Z : Thin}

/-- Constant functor. -/
def constant (X : Thin) {Y : Thin} (y : Y.Obj) : Map X Y :=
  ⟨fun _ => y, fun _ => Y.refl y⟩

/-- Composition, in the order in which the functors are applied. -/
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩

namespace Nerve

/-- The ordinal [n] indexing an n-simplex. -/
def ordinal (n : Nat) : Thin where
  Obj := Fin (n+1)
  le i j := i ≤ j
  refl i := Fin.le_refl i
  trans := Fin.le_trans

end Nerve
end WeakUnits.CutMaps

namespace WeakUnits.Relative

open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve

/-- An ordinal map in the simplex category. -/
abbrev Op (m n : Nat) := Map (ordinal m) (ordinal n)

/-- A simplex of the boundary of the standard n-simplex misses a vertex. -/
def Proper {k n} (a : Op k n) : Prop := ∃ i, ∀ j, a.app j ≠ i

/-- Boundary simplices remain boundary simplices under all reindexings. -/
theorem Proper.pre {m k n} {a : Op k n} (h : Proper a) (b : Op m k) :
    Proper (thenMap b a) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun j => hi (b.app j)⟩

/-- The ith vertex of the standard n-simplex. -/
def vertex {n} (i : Fin (n+1)) : Op 0 n :=
  constant (ordinal 0) (Y := ordinal n) i

/-- The identity ordinal map. -/
def ident (n) : Op n n := ⟨id,fun h => h⟩

/-- A simplicial set with arbitrary monotone reindexings. -/
structure Space where
  obj : Nat → Type
  pull : ∀ {k n}, Op k n → obj n → obj k
  unit : ∀ {n} (z : obj n), pull (ident n) z = z
  comp : ∀ {j k n} (a : Op j k) (b : Op k n) (z : obj n),
    pull a (pull b z) = pull (thenMap a b) z

/-- A map out of the simplicial boundary, with all naturality equations. -/
structure Boundary (S : Space) (n : Nat) where
  atFace : ∀ {k} (a : Op k n), Proper a → S.obj k
  natural : ∀ {m k} (a : Op k n) (h : Proper a) (b : Op m k),
    S.pull b (atFace a h) = atFace (thenMap b a) (h.pre b)

/-- A filler realizes every face of the prescribed boundary. -/
def Fills {S : Space} {n} (b : Boundary S n) (z : S.obj n) : Prop :=
  ∀ {k} (a : Op k n) (h : Proper a), S.pull a z = b.atFace a h

/-- A trivial fibration to the point in the boundary lifting formulation. -/
def Acyclic (S : Space) : Prop :=
  ∀ n (b : Boundary S n), ∃ z, Fills b z

/-- Select the value at either endpoint of an interval. -/
def pick {Z : Type} (i : Fin 2) (x y : Z) : Z := if i = 0 then x else y

/-- A boundary of dimension one consists of its two endpoints. -/
def endpoints {S : Space} (x y : S.obj 0) : Boundary S 1 where
  atFace {k} a _ :=
    S.pull (constant (ordinal k) (Y := ordinal 0) (0 : Fin 1))
      (pick (a.app (0 : Fin (k+1))) x y)
  natural {m k} a h b := by
    rw [S.comp]
    have same : a.app (0 : Fin (k+1)) = (thenMap b a).app (0 : Fin (m+1)) := by
      obtain ⟨i,hi⟩ := h
      have l : (a.app (0 : Fin (k+1)) : Fin 2) ≠ i := hi _
      have r : ((thenMap b a).app (0 : Fin (m+1)) : Fin 2) ≠ i := hi _
      change (_ : Fin 2) = _
      have aux (x y i : Fin 2) (l : x ≠ i) (r : y ≠ i) : x = y := by omega
      exact aux _ _ _ l r
    rw [same]
    rfl

/-- Dependencies are transitive. A larger well-founded relation also
orders auxiliary terms needed after changing a source alphabet. -/
structure Order (W : Type) where
  factor : W → W → Prop
  trans : ∀ {u v w}, factor u v → factor v w → factor u w
  earlier : W → W → Prop
  wf : WellFounded earlier
  smaller : ∀ {v w}, factor v w → earlier v w

variable {W : Type} {I : Order W}

/-- A family closed under proper factors. -/
structure Family (I : Order W) where
  has : W → Prop
  closed : ∀ {v w}, I.factor v w → has w → has v

/-- The family of strict predecessors of a single word. -/
def factors (I : Order W) (w : W) : Family I :=
  ⟨fun v => I.factor v w,fun h k => I.trans h k⟩

/-- The values over all lower labels. -/
abbrev Previous (I : Order W) (X : W → Type) (w : W) :=
  ∀ v, I.factor v w → X v

/-- Extension data for one fixed generator path. A choice in an n-simplex
can be constrained by all choices on proper factors. Such constraints are
stable under every simplicial operator. -/
structure Tower (I : Order W) where
  cell : W → Space
  allow : ∀ w {n}, Previous I (fun v => (cell v).obj n) w → (cell w).obj n → Prop
  stable : ∀ {w k n} (a : Op k n) {s : Previous I (fun v => (cell v).obj n) w}
    {x : (cell w).obj n}, allow w s x →
    allow w (fun v h => (cell v).pull a (s v h)) ((cell w).pull a x)

namespace Tower

variable (T : Tower I) {A B : Family I}

/-- A section on A is a simultaneous solution of all attachment equations. -/
structure Section (A : Family I) (n : Nat) where
  val : ∀ w, A.has w → (T.cell w).obj n
  good : ∀ w (h : A.has w), T.allow w (fun v e => val v (A.closed e h)) (val w h)

/-- Two sections agreeing at every index are equal. -/
theorem section_eq {n} {s t : T.Section A n} (h : ∀ w hw, s.val w hw = t.val w hw) : s = t := by
  cases s
  cases t
  have e := funext fun w => funext (h w)
  dsimp only at e
  cases e
  rfl

/-- The simplicial set of sections of a partial comparison problem. -/
def solutions (A : Family I) : Space where
  obj := T.Section A
  pull a s := ⟨fun w h => (T.cell w).pull a (s.val w h),fun w h => T.stable a (s.good w h)⟩
  unit _ := T.section_eq (fun w _ => (T.cell w).unit _)
  comp _ _ _ := T.section_eq (fun w _ => (T.cell w).comp _ _ _)

/-- Restrict the compatible choices to a smaller closed family. -/
def restrict (incl : ∀ w, A.has w → B.has w) {n} (s : T.Section B n) : T.Section A n :=
  ⟨fun w h => s.val w (incl w h),fun w h => s.good w (incl w h)⟩

/-- A single matching map admits lifts against all boundary inclusions.
This is a relative lifting statement over varying lower simplices. -/
def LocalLift (w : W) : Prop :=
  ∀ {n} (s : T.Section (factors I w) n) (b : Boundary (T.cell w) n),
    (∀ {k} (a : Op k n) (e : Proper a),
      T.allow w (fun v h => (T.cell v).pull a (s.val v h)) (b.atFace a e)) →
    ∃ x, T.allow w s.val x ∧ Fills b x

/-- Lifting property for restriction from B to A. -/
def RelativeLift (incl : ∀ w, A.has w → B.has w) : Prop :=
  ∀ {n} (s : T.Section A n) (b : Boundary (T.solutions B) n),
    (∀ {k} (a : Op k n) (h : Proper a),
      T.restrict incl (b.atFace a h) = (T.solutions A).pull a s) →
    ∃ t : T.Section B n, T.restrict incl t = s ∧ Fills b t

/-- The matching map has a lift over some vertex. -/
def Seed (w : W) : Prop :=
  ∃ s : T.Section (factors I w) 0, ∃ z, T.allow w s.val z

/-- Lifts of single edges from a chosen initial vertex. -/
def EdgeLift (w : W) : Prop :=
  ∀ (p : T.Section (factors I w) 1) (z : (T.cell w).obj 0),
    T.allow w (fun v h => (T.cell v).pull (vertex 0) (p.val v h)) z →
    ∃ t, T.allow w p.val t ∧ (T.cell w).pull (vertex 0) t = z

/-- Relative boundary lifting in positive degrees. This alone permits
the empty extension space, even over a point. -/
def PositiveLift (w : W) : Prop :=
  ∀ {n} (s : T.Section (factors I w) (n+1)) (b : Boundary (T.cell w) (n+1)),
    (∀ {k} (a : Op k (n+1)) (e : Proper a),
      T.allow w (fun v h => (T.cell v).pull a (s.val v h)) (b.atFace a e)) →
    ∃ x, T.allow w s.val x ∧ Fills b x

/-- The extra source in a substitution needs labels only on the proper
factors of the padded word. The whole padded word need not be earlier
and its extension is never used. -/
structure Substitutions where
  needed : W → Family I
  decreases : ∀ w v, (needed w).has v → I.earlier v w
  substitute : ∀ w, T.Section (needed w) 0 → T.Seed w
/-- The constant simplex at a vertex in the section space. -/
def degenerate (x : T.Section A 0) (n) : T.Section A n :=
  (T.solutions A).pull (constant (ordinal n) (Y := ordinal 0) (0 : Fin 1)) x

/-- Every reindexing of a constant simplex is constant at the same vertex. -/
theorem degenerate_pull {n k} (x : T.Section A 0) (a : Op k n) :
    (T.solutions A).pull a (T.degenerate x n) = T.degenerate x k := by
  exact (T.solutions A).comp a (constant (ordinal n) (Y := ordinal 0) (0 : Fin 1)) x

/-- Fix the actual comparison on a smaller closed family. In positive
degrees it must remain its constant simplex, including all degeneracies. -/
def fibre (incl : ∀ w, A.has w → B.has w) (x : T.Section A 0) : Space where
  obj n := {s : T.Section B n // T.restrict incl s = T.degenerate x n}
  pull a s := ⟨(T.solutions B).pull a s.val,
    (congrArg ((T.solutions A).pull a) s.property).trans (T.degenerate_pull x a)⟩
  unit _ := Subtype.ext ((T.solutions B).unit _)
  comp _ _ _ := Subtype.ext ((T.solutions B).comp _ _ _)
end Tower
end WeakUnits.Relative
namespace WeakUnits
namespace Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/ structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k : Nat}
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
/-- The representable simplicial set Δ[n]. -/ def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
/-- A simplicial map. -/ structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
/-- A collection of simplices closed under all simplicial operators. -/ structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y K L : Simp} {A B : Sub X}
/-- All simplices of X. -/ def full (X : Simp) : Sub X where
  has _ := True
  stable _ _ _ := trivial
/-- Inclusion of simplicial subsets. -/ def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- A simplicial map defined on a specified subset. -/ structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
/-- Postcompose a simplicial map. -/ def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- Postcompose a partial map without changing its domain. -/ def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
/-- Restrict to the smaller simplicial subset. -/ def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- The identity simplicial map. -/ def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
namespace Cylinder
/-- The constant simplex at the given endpoint. -/ def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
end Cylinder
open Cylinder (const)
/-- A simplicial homotopy from a to b parametrized by Δ[1]. -/ structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
/-- The equivalence relation generated by simplicial homotopies. -/ inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
/-- Existence of a two-sided inverse up to chains of homotopies. -/ def HEquiv (a : Map X Y) := ∃ g : Map Y X,
  Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
end Pasting
open Pasting (Map Simp Arrow Sub PartialMap HEquiv)
namespace Ordinary
universe u v
/-- An ordinary category with products of arrows written in execution order. -/ structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)
end Ordinary
namespace Theta
/-- Cartesian product of simplicial sets. -/ def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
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
variable {C : Cat}
/-- A contravariant diagram of simplicial sets on the category of shapes. -/ structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
/-- A natural transformation of simplicial presheaves. -/ structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)
namespace Site
/-- A contravariant diagram of sets. -/ structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t
variable {C : Cat} {X Y K L : SetPre C}
/-- A map of set-valued presheaves. -/ structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
/-- Composition of maps of presheaves of sets. -/ def NatMap.seq (p : NatMap X K) (q : NatMap K L) : NatMap X L where
  app x := q.app (p.app x)
  natural f x := by rw [p.natural,q.natural]
/-- A presheaf map is determined by all values on sections. -/
theorem NatMap.ext {p q : NatMap X K} (e : ∀ {x} (s : X.obj x), p.app s = q.app s) : p = q := by
  cases p
  cases q
  cases funext fun x => funext (@e x)
  rfl
end Site
open Site
variable {X Y : Pre C} {m n : Nat}
/-- The presheaf of n-simplices. -/ def Pre.level (X : Pre C) (n : Nat) : SetPre C where
  obj x := (X.obj x).obj n
  res f := (X.act f).app
  ident := X.ident
  comp := X.comp
/-- Apply a simplicial operator at every shape. -/ def Pre.operator (X : Pre C) (u : Pasting.Arrow m n) : NatMap (X.level n) (X.level m) :=
  ⟨fun {x} => (X.obj x).act u,fun f t => ((X.act f).natural u t).symm⟩
/-- The map of presheaves of simplices in the specified degree. -/
def Transform.level (a : Transform X Y) (n : Nat) : NatMap (X.level n) (Y.level n) :=
  ⟨fun {x} => (a.val x).app,a.natural⟩
end Theta
namespace Pasting
open Theta (times)
variable {X Y K L : Simp}
/-- The simplicial mapping space with n-simplices the maps out of X × Δ[n]. -/ def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace Fillers
variable {U : Sub K} {W : Sub L}
/-- The union of the parameter boundary and the boundary in the source. -/ def wall (W : Sub L) (U : Sub K) : Sub (times L K) where
  has t := W.has t.1 ∨ U.has t.2
  stable v _ h := h.imp (W.stable v) (U.stable v)
/-- The inclusion of a simplicial subset in its ambient space. -/
theorem inc (U : Sub K) : Below U (full K) := fun _ _ => trivial
/-- The partial lift has the prescribed boundary and lies over the specified base map. -/
def Fixed (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y)
    (a : PartialMap (wall W U) X) :=
  (∀ {m} (t : L.obj m) (s : K.obj m) h, a.val (t,s) (.inr h) = l.val s h) ∧
  ∀ {m} (z : (times L K).obj m) h, p.app (a.val z h) = r.val z.2 trivial
/-- All parameter inclusions, with the prescribed part kept constant. -/
def Extensible (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap (wall W U) X), Fixed p l r a →
    ∃ q : PartialMap (full (times L K)) X, q.restr (inc _) = a ∧
      ∀ {m} (z : (times L K).obj m), p.app (q.val z trivial) = r.val z.2 trivial
/-- The simplicial subspace of lifts with fixed boundary and base. -/
def solutions (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) :
    Sub (functions K X) where
  has q := ∀ {m} (s : K.obj m) (v : Arrow m _),
    (∀ h, q.app (s,v) = l.val s h) ∧ p.app (q.app (s,v)) = r.val s trivial
  stable u _ h := fun s v => h s (v.comp u)
/-- Every map from a simplicial subset extends to the whole simplicial set. -/ def Acyclic (Z : Simp) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap W Z), ∃ t : Map L Z,
    ∀ {m} (s : L.obj m) h, t.app s = a.val s h
end Fillers
end Pasting
namespace Theta.Indexed
open Site Ordinary Pasting.Fillers
variable {J : Category.{0,0}} {C : Cat} {a b : J.Obj} {n : Nat}
/-- The diagram index is the opposite of J. -/
structure Source (J : Category.{0,0}) (C : Cat) where
  obj : J.Obj → SetPre C
  res : ∀ {a b}, J.Hom a b → NatMap (obj b) (obj a)
  one : ∀ {a x} (s : (obj a).obj x), (res (J.one a)).app s = s
  mul : ∀ {a b c x} (i : J.Hom a b) (j : J.Hom b c) (s : (obj c).obj x),
    (res i).app ((res j).app s) = (res (J.mul i j)).app s
/-- A contravariant diagram of simplicial presheaves. -/ structure Target (J : Category.{0,0}) (C : Cat) where
  obj : J.Obj → Pre C
  res : ∀ {a b}, J.Hom a b → Transform (obj b) (obj a)
  one : ∀ {a x n} (s : ((obj a).obj x).obj n), ((res (J.one a)).val x).app s = s
  mul : ∀ {a b c x n} (i : J.Hom a b) (j : J.Hom b c) (s : ((obj c).obj x).obj n),
    ((res i).val x).app (((res j).val x).app s) = ((res (J.mul i j)).val x).app s
variable {L M : Source J C} {T : Target J C} {X Y K : Simp} {U : Sub K}
/-- A natural transformation of source diagrams. -/ structure SourceMap (L M : Source J C) where
  val : ∀ a, NatMap (L.obj a) (M.obj a)
  natural : ∀ {a b x} (i : J.Hom a b) (s : (L.obj b).obj x),
    (val a).app ((L.res i).app s) = (M.res i).app ((val b).app s)
/-- A natural transformation of target diagrams. -/ structure Change (R T : Target J C) where
  val : ∀ a, Transform (R.obj a) (T.obj a)
  natural : ∀ {a b x n} (i : J.Hom a b) (s : ((R.obj b).obj x).obj n),
    ((val a).val x).app (((R.res i).val x).app s) =
      ((T.res i).val x).app (((val b).val x).app s)
/-- The simplicial set of maps from a presheaf of sets into a simplicial presheaf. -/ def labels (A : SetPre C) (Y : Pre C) : Simp where
  obj n := Site.NatMap A (Y.level n)
  act u f := f.seq (Y.operator u)
  ident _ := Site.NatMap.ext fun _ => (Y.obj _).ident _
  comp u v _ := Site.NatMap.ext fun _ => (Y.obj _).comp u v _
/-- Restrict labellings along the map of sources. -/ def along {A B : SetPre C} (i : Site.NatMap A B) (Y : Pre C) :
    Map (labels B Y) (labels A Y) :=
  ⟨fun t => i.seq t,fun _ _ => rfl⟩
/-- An n-simplex of a natural family of labellings. -/ structure Section (M : Source J C) (T : Target J C) (n : Nat) where
  val : ∀ a, (labels (M.obj a) (T.obj a)).obj n
  natural : ∀ {a b x} (i : J.Hom a b) (s : (M.obj b).obj x),
    (val a).app ((M.res i).app s) = ((T.res i).val x).app ((val b).app s)
/-- A section is determined by its values at all objects. -/
theorem Section.ext {d e : Section M T n} (k : ∀ a, d.val a = e.val a) : d = e := by
  cases d
  cases e
  cases funext k
  rfl
/-- The simplicial space of natural labellings of M in T. -/ def maps (M : Source J C) (T : Target J C) : Simp where
  obj := Section M T
  act u t :=
    ⟨fun a => (labels (M.obj a) (T.obj a)).act u (t.val a),fun i s =>
      (congrArg ((T.obj _).obj _ |>.act u) (t.natural i s)).trans
        (((T.res i).val _).natural u _).symm⟩
  ident t := Section.ext fun a => (labels (M.obj a) (T.obj a)).ident (t.val a)
  comp u v t := Section.ext fun a => (labels (M.obj a) (T.obj a)).comp u v (t.val a)
/-- Restriction of natural labellings along the source map. -/ def project (i : SourceMap L M) (T : Target J C) : Map (maps M T) (maps L T) where
  app t := ⟨fun a => (i.val a).seq (t.val a),fun f s =>
    (congrArg (t.val _).app (i.natural f s)).trans (t.natural f _)⟩
  natural _ _ := rfl
/-- A diagram arrow gives a labelling from the source at its target to the target at its source. -/
def cross (M : Source J C) (T : Target J C) (j : J.Hom a b) :
    Map (maps M T) (labels (M.obj b) (T.obj a)) where
  app {n} t := (t.val b).seq ((T.res j).level n)
  natural v _ := Site.NatMap.ext fun _ => ((T.res j).val _).natural v _
/-- Every objectwise injective homotopy equivalence out of T admits a natural retraction. -/ def Retractable (T : Target J C) : Prop :=
  ∀ {S : Target J C} (i : Change T S),
    (∀ a x n, Function.Injective (@((i.val a).val x).app n)) →
    (∀ a x, HEquiv ((i.val a).val x)) →
    ∃ r : Change S T, ∀ a x n (s : ((T.obj a).obj x).obj n),
      ((r.val a).val x).app (((i.val a).val x).app s) = s
/-- The strict fibre written directly in each simplicial degree. -/
def fibre (p : Map X Y) (l : PartialMap U X) (r : PartialMap (Pasting.full K) Y) : Simp where
  obj n := {z : (Pasting.functions K X).obj n // (solutions p l r).has z}
  act a t := ⟨_,(solutions p l r).stable a t.property⟩
  ident t := Subtype.ext ((Pasting.functions K X).ident t.val)
  comp a b t := Subtype.ext ((Pasting.functions K X).comp a b t.val)
end Theta.Indexed
end WeakUnits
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
abbrev space (X : Pasting.Simp) : TopCat.{0} := SSet.toTop.obj (diagram X)
end
end WeakUnits.Geometry
namespace WeakUnits.Geometry.RelativeTest
open CategoryTheory Theta Theta.Indexed Pasting.Fillers
open Pasting (Simp Arrow PartialMap Sub)
open Relative (Op Tower Family)
noncomputable section

/-- The two ordinal presentations have the same simplicial operators. -/
def ordinal {m n} (v : Arrow m n) : Op m n where
  app i := ⟨v.atV i.val (Nat.le_of_lt_succ i.isLt),
    Nat.lt_succ_of_le (v.bound _ _)⟩
  mono {_ _} h := v.mono _ _ _ _ h

def run (D : Relative.Space) : Simp where
  obj := D.obj
  act v := D.pull (ordinal v)
  ident _ := D.unit _
  comp a b _ := D.comp (ordinal a) (ordinal b) _

/-- All parameters extend, including the empty parameter. -/
def CompleteFibre (Z : Simp) : Prop :=
  Nonempty (Z.obj 0) ∧
  (∀ {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ diagram Z),
      ∃ g : B ⟶ diagram Z, i ≫ g = f) ∧
  ContractibleSpace (space Z)

/-- A presentation of the strict fibre by well-founded attachment data.
Only local lifting and substitutions are needed. -/
def Presentation (Z : Simp) : Prop :=
  ∃ (W : Type) (I : Relative.Order W) (T : Tower I)
    (A B : Family I) (incl : ∀ w, A.has w → B.has w) (x : T.Section A 0),
    Nonempty T.Substitutions ∧ (∀ w, T.EdgeLift w) ∧ (∀ w, T.PositiveLift w) ∧
    ∃ (i : Pasting.Map Z (run (T.fibre incl x)))
      (r : Pasting.Map (run (T.fibre incl x)) Z),
        ∀ {n} (a : Z.obj n), r.app (i.app a) = a

variable {W : Type} {I : Relative.Order W} {J : Ordinary.Category.{0,0}}
  {C : Theta.Cat} {L M : Source J C} {T : Target J C} {K : Simp} {U : Sub K}

/-- The realized section spaces and all relative fibres of the same tower.
The chosen path on the smaller family is held fixed in all degrees. -/
theorem relative_space (D : Tower I) (s : D.Substitutions)
    (edge : ∀ w, D.EdgeLift w) (pos : ∀ w, D.PositiveLift w) :
    (∀ A : Family I, CompleteFibre (run (D.solutions A))) ∧
    (∀ A B : Family I, ∀ (incl : ∀ w, A.has w → B.has w) (x : D.Section A 0),
      CompleteFibre (run (D.fibre incl x))) := by
  sorry

/-- Natural lifts of a prescribed square. Taking K to be the interval
and U its boundary fixes both endpoints. No arrowwise contractibility
assumption is used. -/
theorem natural_space (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T)) (h : Retractable T)
    (e : top.post (project i T) = base.restr (inc U))
    (p : ∀ {a b} (j : J.Hom a b), Presentation (fibre (along (i.val b) (T.obj a))
      (top.post (cross M T j)) (base.post (cross L T j)))) :
    (∃ q : PartialMap (Pasting.full K) (maps M T),
      q.restr (inc U) = top ∧ q.post (project i T) = base) ∧
    Extensible (project i T) top base ∧ CompleteFibre (fibre (project i T) top base) := by
  sorry

end
end WeakUnits.Geometry.RelativeTest
