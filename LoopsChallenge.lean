module
public import Std
@[expose] public section

/-! # Based nullhomotopy from the action of loops
We test the map on components induced by the fibre inclusion in
the pullback of the based path fibration. The fibrancy hypothesis
is the lifting criterion for both endpoint evaluations. -/
namespace WeakUnits
namespace Components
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
end Components

namespace Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k : Nat}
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
/-- The representable simplicial set Δ[n]. -/
def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
/-- A simplicial map. -/
structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
/-- A collection of simplices closed under all simplicial operators. -/
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y K L : Simp} {A B C : Sub X}
/-- Inclusion of simplicial subsets. -/
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- A simplicial map defined on a specified subset. -/
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
variable {Z : Simp} {m n : Nat}
/-- Equality of simplicial maps follows from equality on all simplices. -/
theorem Map.ext {f g : Map X Y} (h : ∀ {n} (x : X.obj n), f.app x = g.app x) : f = g := by
  cases f
  cases g
  cases funext fun n => funext (@h n)
  rfl
/-- Postcompose a simplicial map. -/
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- Postcompose a partial map without changing its domain. -/
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L where
  val x h := p.app (f.val x h)
  natural b x h := by rw [f.natural, p.natural]
/-- Restrict to the smaller simplicial subset. -/
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- Right lifting property of p against the inclusion h. -/
def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
/-- The right lifting property against all inclusions of simplicial subsets. -/
def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
namespace Cylinder
/-- The constant simplex at the given endpoint. -/
def const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
end Cylinder
open Cylinder (const)
/-- A simplicial homotopy from a to b parametrized by Δ[1]. -/
structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
/-- The constant simplicial set on D. -/
def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl

open Components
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
/-- Projection to connected components is a trivial fibration. -/
def Truncated (X : Simp) := TrivialFibration X.quotient
/-- The constant n-simplex at a vertex. -/
def Simp.constant (X : Simp) (x : X.obj 0) (n : Nat) : X.obj n := X.act (Arrow.drop n) x
/-- Restriction preserves constant simplices. -/
theorem Simp.constant_natural (X : Simp) (x : X.obj 0) (u : Arrow m n) :
    X.act u (X.constant x n) = X.constant x m := X.comp u _ _
/-- The constant zero-simplex of a vertex is the vertex itself. -/
theorem Simp.constant_zero (X : Simp) (x : X.obj 0) : X.constant x 0 = x :=
  (congrArg (fun f => X.act f x) Arrow.zero).trans (X.ident x)
end Pasting

namespace Theta
open Pasting (Arrow Simp Map simplex)
/-- Cartesian product of simplicial sets. -/
def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
end Theta

namespace Pasting
open Theta (times)
open Cylinder (const)
variable {X Y Z : Simp} {n : Nat}
/-- The simplicial mapping space with n-simplices the maps out of X × Δ[n]. -/
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace PathObject
/-- The simplicial path space with parameter Δ[1]. -/
abbrev path (X : Simp) := functions (simplex 1) X
/-- Evaluation of paths at one endpoint. -/
def ev (X : Simp) (i : Fin 2) : Map (path X) X where
  app t := t.app (const i _,Arrow.ident _)
  natural u t := t.natural u (const i _,Arrow.ident _)
end PathObject
namespace Fillers
/-- The unique map to the terminal simplicial set. -/
def terminate (X : Simp) : Map X (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
/-- The constant map at a vertex. -/
def basepoint (x : X.obj 0) : Map (discrete Unit) X :=
  ⟨fun _ => X.constant x _,fun u _ => (X.constant_natural x u).symm⟩
end Fillers
end Pasting

namespace Bar.Diagram.Base
open Pasting Pasting.Fillers Pasting.PathObject
variable {X Z : Simp} {m n : Nat}

/-- A path from z to f(t), with the endpoint t in the source recorded. -/
structure TrackAt (f : Map X Z) (z : Z.obj 0) (n : Nat) where
  point : X.obj n
  line : (path Z).obj n
  start : Z.constant z n = (ev Z ⟨0,by decide⟩).app line
  finish : (ev Z ⟨1,by decide⟩).app line = f.app point

variable {f : Map X Z} {z : Z.obj 0}

/-- A point with a path is determined by these two entries. -/
theorem TrackAt.ext {a b : TrackAt f z n} (e : a.point = b.point) (r : a.line = b.line) :
    a = b := by cases a; cases b; cases e; cases r; rfl

/-- The homotopy fibre with paths running from z to the image. -/
def pullPaths (f : Map X Z) (z : Z.obj 0) : Simp where
  obj := TrackAt f z
  act u t := ⟨X.act u t.point,(path Z).act u t.line,
    (Z.constant_natural z u).symm.trans ((congrArg (Z.act u) t.start).trans
      ((ev Z ⟨0,by decide⟩).natural u _).symm),
    ((ev Z ⟨1,by decide⟩).natural u _).trans ((congrArg (Z.act u) t.finish).trans
      (f.natural u _).symm)⟩
  ident _ := TrackAt.ext (X.ident _) rfl
  comp u v _ := TrackAt.ext (X.comp u v _) rfl

/-- Both endpoints of each path are constant at z. -/
abbrev closedPaths (z : Z.obj 0) := pullPaths (basepoint z) z

/-- Include loops at the image by fixing the source point to be x. -/
def includeLoops (f : Map X Z) (x : X.obj 0) :
    Map (closedPaths (f.app x)) (pullPaths f (f.app x)) where
  app t := ⟨X.constant x _,t.line,t.start,t.finish.trans (f.natural _ x).symm⟩
  natural u _ := TrackAt.ext (X.constant_natural x u).symm rfl

/-- A based contraction exists exactly when the fibre inclusion
is injective on components. Only the one indicated fibre needs
contractible components. -/
theorem based_criterion (f : Map X Z) (x : X.obj 0) (h : ∀ t, X.cls x = X.cls t)
    (k : ∀ i, TrivialFibration (ev Z i)) (z : Truncated (closedPaths (f.app x))) :
    (∃ H : Homotopy ((terminate X).thenMap (basepoint (f.app x))) f,
      ∀ (n : Nat) (u : Arrow n 1), H.run (X.constant x n) u = Z.constant (f.app x) n)
    ↔ Function.Injective (includeLoops f x).components := by sorry
end Bar.Diagram.Base
end WeakUnits
