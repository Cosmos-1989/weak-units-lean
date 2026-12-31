module
public import Std

@[expose] public section

/-!
# Active refinement of an ordered partition

A slot is represented by its event support. Restrict the old cuts to
a smaller support and forget improper or repeated cuts. The criterion
also covers empty slots and constant ordinal maps.
-/
namespace WeakUnits.Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj

namespace Arrow
variable {m n k : Nat}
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
end WeakUnits.Pasting

namespace WeakUnits.Theta.Support.Ordinal
open WeakUnits.Pasting
/-- An active ordinal map preserves both endpoints. -/
def Active {m n} (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n
end WeakUnits.Theta.Support.Ordinal

namespace WeakUnits.Orders
universe u
variable {E : Type u}
/-- Inclusion of subsets represented by Boolean functions. -/
def Included (p q : E → Bool) : Prop := ∀ x, p x = true → q x = true
end WeakUnits.Orders

namespace WeakUnits.Join
open WeakUnits.Orders
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop}

/-- The cut has members and nonmembers in the indicated subset. -/
def Across (P : E → Prop) (p : E → Bool) :=
  (∃ x, P x ∧ p x = true) ∧ (∃ x, P x ∧ p x = false)

/-- A nested collection of nonempty proper ideals supported on P. -/
structure Levels (R : E → E → Prop) (P : E → Prop) where
  has : (E → Bool) → Prop
  across : ∀ {p}, has p → Across P p
  support : ∀ {p}, has p → ∀ x, p x = true → P x
  ideal : ∀ {p}, has p → ∀ x y, P x → R x y → p y = true → p x = true
  chain : ∀ {p q}, has p → has q → Included p q ∨ Included q p

namespace Levels
/-- Restrict a Boolean cut to Q, assigning false outside Q. -/
noncomputable def mask (Q : E → Prop) (p : E → Bool) (x : E) : Bool := by
  classical
  exact if Q x then p x else false

/-- The masked cut marks precisely the members of Q marked by the original. -/
theorem mark {p : E → Bool} {x : E} : mask Q p x = true ↔ Q x ∧ p x = true := by
  classical
  by_cases e : Q x <;> simp [mask,e]

/-- Intersect the cuts with the smaller set and discard trivial intersections. -/
noncomputable def crop (h : ∀ x, Q x → P x) (f : Levels R P) : Levels R Q where
  has q := Across Q q ∧ ∃ p, f.has p ∧ mask Q p = q
  across a := a.1
  support := by
    rintro _ ⟨_,p,_,rfl⟩ x t
    exact (mark.mp t).1
  ideal := by
    rintro _ ⟨_,p,a,rfl⟩ x y u v w
    exact mark.mpr ⟨u,f.ideal a x y (h x u) v (mark.mp w).2⟩
  chain := by
    rintro _ _ ⟨_,p,a,rfl⟩ ⟨_,q,b,rfl⟩
    exact (f.chain a b).imp
      (fun k x e => mark.mpr ((mark.mp e).imp_right (k x)))
      (fun k x e => mark.mpr ((mark.mp e).imp_right (k x)))
end Levels
end WeakUnits.Join

namespace WeakUnits.Cutting
open Join Orders
variable {E : Type} {R : E → E → Prop} {P : E → Prop}
/-- The characteristic function of the whole support. -/
noncomputable def total (P : E → Prop) (x : E) : Bool := by
  classical
  exact decide (P x)

/-- The empty Boolean cut. -/
def zero (_ : E) := false

/-- Enumeration of the cuts with the empty and full cuts at the ends. -/
structure Scale (F : Levels R P) (n : Nat) where
  cut : ∀ i, i ≤ n → E → Bool
  first : cut 0 (Nat.zero_le _) = zero
  last : cut n (Nat.le_refl _) = total P
  order : ∀ i j hi hj, Included (cut i hi) (cut j hj) ↔ i ≤ j
  inner : ∀ p, F.has p ↔ ∃ i, ∃ h : i < n, 0 < i ∧ cut i (Nat.le_of_lt h) = p
end WeakUnits.Cutting

namespace WeakUnits.Cutting.Scale
open Join Join.Levels Orders Pasting Theta.Support
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop}
  {F : Levels R P} {G : Levels R Q} {H : Levels R S} {m n k : Nat}

/-- The ordinal map identifies each restricted cut with its indexed target cut. -/
def Tracks (A : Scale F m) (B : Scale G n) (f : Arrow m n) :=
  ∀ i hi, B.cut _ (f.bound i hi) = mask Q (A.cut i hi)

variable {A : Scale F m} {B : Scale G n} {C : Scale H k}
    {f g : Arrow m n} {d : Arrow n k}

/-- Maps tracking nested restrictions compose. -/
theorem Tracks.comp (incl : ∀ x, S x → Q x) (h : Tracks A B f) (t : Tracks B C d) :
    Tracks A C (f.comp d) := by sorry

/-- The restricted cuts occur in the target chain precisely when a unique active map tracks them. -/
theorem ordinal (A : Scale F m) (B : Scale G n) (incl : ∀ x, Q x → P x) :
    (∀ p, (crop incl F).has p → G.has p) ↔
      ∃ f, Ordinal.Active f ∧ Tracks A B f ∧ ∀ g, Tracks A B g → g = f := by sorry

end WeakUnits.Cutting.Scale

/-! ## Change of generators on a proper refinement order

The graph of a covering has unique lifts both upwards and downwards.
The cone test forces every fibre to consist of a single point.
-/
namespace WeakUnits.CutMaps
/-- A preorder regarded as a thin category. -/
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
/-- The constant monotone map. -/
def constant (X : Thin) {Y : Thin} (y : Y.Obj) : Map X Y :=
  ⟨fun _ => y, fun _ => Y.refl y⟩

/-- Composition, in the order in which the functors are applied. -/
def thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.app (f.app x), fun a => g.mono (f.mono a)⟩
namespace Nerve
/-- The ordinal [n] as a thin category. -/
def ordinal (n : Nat) : Thin where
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

/-- An n-simplex of the nerve of a thin category. -/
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
variable {C : Thin}
/-- A simplicial subset. -/
structure Part (X : Space) where
  holds : ∀ {k}, X.obj k → Prop
  stable : ∀ {m k} (a : Op m k) (x : X.obj k), holds x → holds (X.pull a x)
/-- The constant simplex at one end of the interval. -/
def endpoint (k : Nat) (b : Bool) : Simplex interval k := constant _ (Y := interval) b
/-- Every vertex of the simplex satisfies the predicate. -/
def All (P : C.Obj → Prop) {k} (s : Simplex C k) : Prop := ∀ i, P (s.app i)

/-- Restriction preserves a condition on all vertices. -/
theorem All.pre {P : C.Obj → Prop} {m k} {s : Simplex C k} (h : All P s)
    (a : Op m k) : All P (thenMap a s) := fun i => h (a.app i)
end Terminal
end WeakUnits.Relative

namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative WeakUnits.Relative.Terminal
variable {C D : Thin} {P Q : C.Obj → Prop} {K X : Space} {V : Part X}

/-- Maps to K defined on NC|P × X and on NC × V. -/
def Domain (P : C.Obj → Prop) (V : Part X) {n} (s : Simplex C n) (x : X.obj n) : Prop :=
  All P s ∨ V.holds x

/-- A natural labelling on the indicated union of subspaces. -/
structure Label (P : C.Obj → Prop) (V : Part X) (K : Space) where
  val : ∀ {n} (s : Simplex C n) (x : X.obj n), Domain P V s x → K.obj n
  nat : ∀ {n m} (a : Op m n) (s : Simplex C n) (x : X.obj n) (h : Domain P V s x),
    K.pull a (val s x h) = val (thenMap a s) (X.pull a x)
      (h.imp (fun p => p.pre a) (V.stable a x))

/-- The two labellings agree throughout their common domain. -/
def Contains (a : Label P V K) (b : Label Q V K) : Prop :=
  ∀ {n} (s : Simplex C n) (x : X.obj n) (p : Domain P V s x) (q : Domain Q V s x),
    a.val s x p = b.val s x q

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

/-- The predicate selecting every object. -/
abbrev total (C : Thin) := fun _ : C.Obj => True
/-- The preorder obtained by adjoining a greatest element. -/
def coneLe (C : Thin) : Option C.Obj → Option C.Obj → Prop
  | _,none => True
  | none,some _ => False
  | some x,some y => C.le x y

/-- Adjoin a new terminal object, represented by none. -/
def cone (C : Thin) : Thin where
  Obj := Option C.Obj
  le := coneLe C
  refl x := by cases x <;> first | exact True.intro | exact C.refl _
  trans := by
    intro x y z p q
    cases x <;> cases y <;> cases z <;> simp only [coneLe] at * <;>
      first | contradiction | exact True.intro | exact C.trans p q

/-- The original full subcategory before adjoining the cone point. -/
def rim (C : Thin) : (cone C).Obj → Prop
  | none => False
  | some _ => True

/-- Nerve inclusion in the cone tested with arbitrary parameter monomorphisms. -/
def Conical (C : Thin) : Prop :=
  ∀ {X K : Space} {V : Part X}, Kan K → ∀ a : Label (rim C) V K,
    ∃ f : Label (total (cone C)) V K, Contains a f
namespace Covering
variable {A B : Thin} {p : Map A B}
/-- Existence and uniqueness of lifts both up and down in the orders. -/
structure Lifts (p : Map A B) : Prop where
  up : ∀ x b, B.le (p.app x) b → ∃ y, p.app y = b ∧ A.le x y
  down : ∀ x b, B.le b (p.app x) → ∃ y, p.app y = b ∧ A.le y x
  right : ∀ {x y z}, A.le x y → A.le x z → p.app y = p.app z → y = z
  left : ∀ {x y z}, A.le x z → A.le y z → p.app x = p.app y → x = y
/-- Between conical orders these lifting conditions force a bijection. -/
theorem Lifts.bijective (H : Lifts p) (u : Conical A) (v : Conical B) :
    Function.Injective p.app ∧ Function.Surjective p.app := by sorry

end Covering
end WeakUnits.Join
