module
public import WeakUnits.Components

@[expose] public section

/-!
# The two constructions of Proposition 15.1

An n-fold simplicial space is a functor on n horizontal simplex categories
and one vertical simplex category, contravariant in every direction. We work
with all monotone maps, including degeneracies. The subspace H consists of
the simplices for which a vertex in any horizontal direction makes the
remaining inner directions and the space direction constant. D takes
components in the space direction of H. The separate fibre calculation
identifies this description with the recursive construction in §15.

No completion or weak-equivalence assertion is built into the definitions.
-/

namespace WeakUnits.Tamsamani
open WeakUnits.Components
universe u v w

/-- A monotone map of nonempty finite ordinals. -/
structure Delta (k l : Nat) where
  app : Fin (k+1) → Fin (l+1)
  mono : ∀ i j, i ≤ j → app i ≤ app j

namespace Delta
variable {k l m : Nat}

def ident (k : Nat) : Delta k k := ⟨id, fun _ _ h => h⟩
def comp (f : Delta k l) (g : Delta l m) : Delta k m :=
  ⟨fun i => g.app (f.app i), fun i j h => g.mono _ _ (f.mono i j h)⟩
def point (i : Fin (k+1)) : Delta 0 k := ⟨fun _ => i, fun _ _ _ => Fin.le_refl i⟩
def drop (k : Nat) : Delta k 0 := ⟨fun _ => 0, fun _ _ _ => Fin.le_refl _⟩

theorem ext {a b : Delta k l} (h : ∀ i, a.app i = b.app i) : a = b := by
  cases a; cases b; cases funext h; rfl

@[simp] theorem id_comp (f : Delta k l) : (ident k).comp f = f := rfl
@[simp] theorem comp_id (f : Delta k l) : f.comp (ident l) = f := rfl
@[simp] theorem comp_drop (f : Delta k l) : f.comp (drop l) = drop k := rfl
@[simp] theorem point_comp (i : Fin (k+1)) (f : Delta k l) :
    (point i).comp f = point (f.app i) := rfl
theorem to_zero (f : Delta k 0) : f = drop k :=
  ext fun _ => by omega
theorem from_zero (f : Delta 0 k) : f = point (f.app 0) :=
  ext fun i => congrArg f.app (by omega)

def edge (i j : Fin (k+1)) (h : i ≤ j) : Delta 1 k where
  app a := if a.val = 0 then i else j
  mono := by
    intro a b e
    split <;> split
    · exact Fin.le_refl _
    · exact h
    · rename_i ha hb; exact False.elim (ha (Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq hb))))
    · exact Fin.le_refl _

end Delta

/-- The first coordinate is outermost. -/
def Shape : Nat → Type
  | 0 => Unit
  | n+1 => Nat × Shape n

def zero : (n : Nat) → Shape n
  | 0 => ()
  | n+1 => (0, zero n)

/-- The horizontal maps of a rectangular multisimplex. -/
def Op : {n : Nat} → Shape n → Shape n → Type
  | 0, _, _ => Unit
  | n+1, p, q => Delta p.1 q.1 × Op (n := n) p.2 q.2

namespace Op

def ident : {n : Nat} → (p : Shape n) → Op p p
  | 0, _ => ()
  | n+1, p => (Delta.ident p.1, ident (n := n) p.2)

def comp : {n : Nat} → {p q r : Shape n} → Op p q → Op q r → Op p r
  | 0, _, _, _, _, _ => ()
  | n+1, _, _, _, f, g => (f.1.comp g.1, comp (n := n) f.2 g.2)

def drop : {n : Nat} → (p : Shape n) → Op p (zero n)
  | 0, _ => ()
  | n+1, p => (Delta.drop p.1, drop (n := n) p.2)

def first : {n : Nat} → (p : Shape n) → Op (zero n) p
  | 0, _ => ()
  | n+1, p => (Delta.point 0, first (n := n) p.2)

variable {n : Nat} {p q r : Shape n}

@[simp] theorem id_comp (f : Op p q) : comp (ident p) f = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)

@[simp] theorem comp_id (f : Op p q) : comp f (ident q) = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)

@[simp] theorem comp_drop (f : Op p q) : comp f (drop q) = drop p := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)

theorem to_zero (f : Op p (zero n)) : f = drop p := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext (Delta.to_zero f.1) (ih f.2)

theorem assoc {s : Shape n} (a : Op p q) (b : Op q r) (c : Op r s) :
    comp (comp a b) c = comp a (comp b c) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih a.2 b.2 c.2)

/-- The two operators agree down to some horizontal direction in which
the source is [0]. The remaining inner operators may be arbitrary. -/
def Agree : {n : Nat} → {p q : Shape n} → Op p q → Op p q → Prop
  | 0, _, _, _, _ => False
  | n+1, p, _, a, b => a.1 = b.1 ∧ (p.1 = 0 ∨ Agree (n := n) a.2 b.2)

theorem Agree.post {a b : Op p q} (e : Agree a b) (c : Op q r) :
    Agree (comp a c) (comp b c) := by
  induction n with
  | zero => exact False.elim e
  | succ n ih =>
    exact ⟨congrArg (fun f : Delta p.1 q.1 => f.comp c.1) e.1,
      e.2.imp_right (fun h => ih h c.2)⟩

end Op

/-- Strictly functorial multisimplicial space. -/
structure Space (n : Nat) where
  pt : Shape n → Nat → Type u
  res : ∀ {p q k l}, Op p q → Delta k l → pt q l → pt p k
  ident : ∀ {p k} (x : pt p k), res (Op.ident p) (Delta.ident k) x = x
  comp : ∀ {p q r k l m} (a : Op p q) (b : Op q r) (s : Delta k l) (t : Delta l m)
    (x : pt r m), res a s (res b t x) = res (Op.comp a b) (s.comp t) x

variable {n : Nat} {X : Space.{u} n} {Y : Space.{v} n} {Z : Space.{w} n}

/-- Naturality with respect to every horizontal and vertical operator. -/
structure Hom (X : Space.{u} n) (Y : Space.{v} n) where
  app : ∀ {p k}, X.pt p k → Y.pt p k
  nat : ∀ {p q k l} (a : Op p q) (s : Delta k l) (x : X.pt q l),
    app (X.res a s x) = Y.res a s (app x)

namespace Hom

def id (X : Space n) : Hom X X := ⟨fun x => x,fun _ _ _ => rfl⟩
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x => g.app (f.app x),fun a s x => by rw [f.nat,g.nat]⟩

theorem ext {f g : Hom X Y} (e : ∀ {p k} (x : X.pt p k), f.app x = g.app x) :
    f = g := by
  cases f; cases g
  have h := funext fun p => funext fun k => funext (@e p k)
  cases h; rfl

end Hom

/-- All horizontal vertex restrictions, at every depth, are constant
in the directions remaining below the vertex, including space. -/
def Good (X : Space n) {q l} (x : X.pt q l) : Prop :=
  ∀ {p k} (a b : Op p q), Op.Agree a b → ∀ s t : Delta k l,
    X.res a s x = X.res b t x

def Globular (X : Space n) : Prop := ∀ {p k} (x : X.pt p k), Good X x

theorem Good.map {p k} {x : X.pt p k} (h : Good X x) (f : Hom X Y) : Good Y (f.app x) := by
  intro q l a b e s t
  rw [← f.nat,← f.nat,h a b e s t]

theorem Good.res {q l} {x : X.pt q l} (h : Good X x) {p k} (a : Op p q) (s : Delta k l) :
    Good X (X.res a s x) := by
  intro r m f g e t v
  rw [X.comp,X.comp]
  exact h _ _ (e.post a) _ _

/-- The intermediate space in §15. -/
def H (X : Space n) : Space n where
  pt p k := {x : X.pt p k // Good X x}
  res a s x := ⟨_, Good.res x.property a s⟩
  ident x := Subtype.ext (X.ident x.val)
  comp a b s t x := Subtype.ext (X.comp a b s t x.val)

def inclusion (X : Space n) : Hom (H X) X := ⟨fun x => x.val,fun _ _ _ => rfl⟩

theorem globular_H (X : Space n) : Globular (H X) := by
  intro p k x q l a b e s t
  exact Subtype.ext (x.property a b e s t)

def mapH (f : Hom X Y) : Hom (H X) (H Y) where
  app x := ⟨_, Good.map x.property f⟩
  nat a s x := Subtype.ext (f.nat a s x.val)

theorem mapH_id (X : Space n) : mapH (Hom.id X) = Hom.id (H X) := rfl
theorem mapH_comp (f : Hom X Y) (g : Hom Y Z) :
    mapH (f.comp g) = (mapH f).comp (mapH g) := rfl
theorem inclusion_natural (f : Hom X Y) :
    (mapH f).comp (inclusion Y) = (inclusion X).comp f := rfl

def lift (g : Globular X) (f : Hom X Y) : Hom X (H Y) where
  app x := ⟨_, Good.map (g x) f⟩
  nat a s x := Subtype.ext (f.nat a s x)

theorem lift_natural (g : Globular X) (f : Hom X Y) (u : Hom Y Z) :
    lift g (f.comp u) = (lift g f).comp (mapH u) := rfl

/-- Unique factorization of every map out of a globular diagram. -/
theorem factorization (g : Globular X) (f : Hom X Y) :
    ∃ l : Hom X (H Y), l.comp (inclusion Y) = f ∧
      ∀ k : Hom X (H Y), k.comp (inclusion Y) = f → k = l := by
  refine ⟨lift g f,rfl,?_⟩
  intro k e
  apply Hom.ext
  intro p i x
  exact Subtype.ext (congrArg (fun a : Hom X Y => a.app x) e)

end WeakUnits.Tamsamani

namespace WeakUnits.Tamsamani
open WeakUnits.Components
universe u v w

variable {n : Nat} {X : Space.{u} n} {Y : Space.{v} n} {Z : Space.{w} n}
  {p q r : Shape n} {k l : Nat}

def atVertex (X : Space n) (i : Fin (k+1)) (x : X.pt p k) : X.pt p 0 :=
  X.res (Op.ident p) (Delta.point i) x

/-- The graph used to compute the components in the space direction. -/
def edges (X : Space n) (p : Shape n) : Graph (X.pt p 0) where
  edge a b := ∃ t : X.pt p 1, atVertex X 0 t = a ∧ atVertex X 1 t = b
  deg a := by
    refine ⟨X.res (Op.ident p) (Delta.drop 1) a, ?_, ?_⟩ <;>
      unfold atVertex <;> rw [X.comp,Op.id_comp] <;>
      exact (congrArg (fun d => X.res (Op.ident p) d a)
        (Delta.ext (fun i => Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm) : _ = Delta.ident 0)).trans (X.ident a)

/-- Components at one horizontal shape. -/
abbrev Pc (X : Space n) (p : Shape n) := Pi (edges X p)
def cls (X : Space n) (x : X.pt p 0) : Pc X p := Quotient.mk (classes (edges X p)) x

theorem edge_vertices (x : X.pt p k) (i j : Fin (k+1)) (le : i ≤ j) :
    (edges X p).edge (atVertex X i x) (atVertex X j x) := by
  refine ⟨X.res (Op.ident p) (Delta.edge i j le) x, ?_, ?_⟩ <;>
    unfold atVertex <;> rw [X.comp,Op.id_comp] <;> rfl

theorem same_class (x : X.pt p k) (i j : Fin (k+1)) :
    cls X (atVertex X i x) = cls X (atVertex X j x) := by
  apply Quotient.sound
  by_cases le : i ≤ j
  · exact Path.step (edge_vertices x i j le)
  · exact Path.rev (Path.step (edge_vertices x j i (by omega)))

theorem vertex_res (a : Op p q) (s : Delta k l) (i : Fin (k+1)) (x : X.pt q l) :
    atVertex X i (X.res a s x) = X.res a (Delta.ident 0) (atVertex X (s.app i) x) := by
  unfold atVertex
  rw [X.comp,X.comp,Op.id_comp,Op.comp_id]; rfl

def pcRes (X : Space n) (a : Op p q) : Pc X q → Pc X p :=
  Quotient.lift (fun x => cls X (X.res a (Delta.ident 0) x)) (by
    intro x y e
    apply Quotient.sound
    apply Path.map (fun x => X.res a (Delta.ident 0) x) _ e
    rintro _ _ ⟨t,rfl,rfl⟩
    exact ⟨X.res a (Delta.ident 1) t,vertex_res _ _ _ _,vertex_res _ _ _ _⟩)

def pcMap (f : Hom X Y) (p : Shape n) : Pc X p → Pc Y p :=
  Quotient.lift (fun x => cls Y (f.app x)) (by
    intro x y e
    apply Quotient.sound
    apply Path.map (fun x => f.app x) _ e
    rintro _ _ ⟨t,rfl,rfl⟩
    exact ⟨f.app t,(f.nat _ _ _).symm,(f.nat _ _ _).symm⟩)

/-- The discrete multisimplicial space of vertical component sets. -/
def discrete (X : Space n) : Space n where
  pt p _ := Pc X p
  res a _ := pcRes X a
  ident x := by
    induction x using Quotient.inductionOn with
    | _ t => exact congrArg (cls X) (X.ident t)
  comp a b _ _ x := by
    induction x using Quotient.inductionOn with
    | _ t => exact congrArg (cls X) (X.comp a b (Delta.ident 0) (Delta.ident 0) t)

def discreteMap (f : Hom X Y) : Hom (discrete X) (discrete Y) where
  app := fun {p _} => pcMap f p
  nat a _ x := by
    induction x using Quotient.inductionOn with
    | _ t => exact congrArg (cls Y) (f.nat a (Delta.ident 0) t)

theorem discrete_id (X : Space n) : discreteMap (Hom.id X) = Hom.id (discrete X) := by
  apply Hom.ext
  intro p k x
  induction x using Quotient.inductionOn with | _ => rfl

theorem discrete_comp (f : Hom X Y) (g : Hom Y Z) :
    discreteMap (f.comp g) = (discreteMap f).comp (discreteMap g) := by
  apply Hom.ext
  intro p k x
  induction x using Quotient.inductionOn with | _ => rfl

/-- The class of any vertex gives the canonical projection on spaces. -/
def projection (X : Space n) : Hom X (discrete X) where
  app x := cls X (atVertex X 0 x)
  nat a s x := by
    rw [vertex_res]
    exact congrArg (pcRes X a) (same_class x (s.app 0) 0)

theorem projection_natural (f : Hom X Y) :
    f.comp (projection Y) = (projection X).comp (discreteMap f) := by
  apply Hom.ext
  intro p k x
  exact congrArg (cls Y) (f.nat (Op.ident p) (Delta.point 0) x).symm

theorem globular_discrete (g : Globular X) : Globular (discrete X) := by
  intro p k x q l a b e s t
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (cls X) (g x a b e (Delta.ident 0) (Delta.ident 0))

/-- Here D includes the embedding as a discrete multisimplicial space. -/
def D (X : Space n) := discrete (H X)
def mapD (f : Hom X Y) : Hom (D X) (D Y) := discreteMap (mapH f)
def left (X : Space n) : Hom (H X) (D X) := projection (H X)

theorem globular_D (X : Space n) : Globular (D X) := globular_discrete (globular_H X)
theorem mapD_id (X : Space n) : mapD (Hom.id X) = Hom.id (D X) := discrete_id (H X)
theorem mapD_comp (f : Hom X Y) (g : Hom Y Z) :
    mapD (f.comp g) = (mapD f).comp (mapD g) := discrete_comp (mapH f) (mapH g)
theorem left_natural (f : Hom X Y) :
    (mapH f).comp (left Y) = (left X).comp (mapD f) := projection_natural _

theorem projection_on_vertices (x : X.pt p 0) : (projection X).app x = cls X x := by
  have h : Delta.point (k := 0) 0 = Delta.ident 0 := Delta.ext fun _ => by omega
  exact congrArg (cls X) ((congrArg (fun a => X.res (Op.ident p) a x) h).trans (X.ident x))

/-- All maps from globular discrete diagrams into X factor uniquely through H.
Composition with the left leg is strictly natural also in X. -/
theorem comparison_natural (g : Globular X) (f : Hom X Y) (u : Hom Y Z) :
    (lift g (f.comp u)).comp (left Z) = ((lift g f).comp (left Y)).comp (mapD u) := by
  rw [lift_natural]
  exact congrArg (fun k => (lift g f).comp k) (left_natural u)

end WeakUnits.Tamsamani
