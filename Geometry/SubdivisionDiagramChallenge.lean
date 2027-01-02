module
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.Order.Hom.Basic

@[expose] public section

/-! # Subdivisions over a category of base presentations

The input specifies only the lower-dimensional maps and the assignment of
events to slots, together with the ancestor of each refined slot. At the top
level an object adds a nonempty-block layering of the events in each slot.
A map over a base map is a tuple of active ordinal maps which place each
event in the image of its old interval.

The conclusion constructs the entire diagram of ideal chains, including
its restriction functors, and an isomorphism over the given base category.
No thinness of the base is required.
-/

namespace WeakUnits.Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj

namespace Arrow
variable {m n k : Nat}
theorem ext {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl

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

/-- Some finite list contains every element. -/
def Listed (X : Type) := ∃ s : List X, ∀ x, x ∈ s
end WeakUnits.Join

namespace WeakUnits.Cutting
open Join
variable {E : Type} {R : E → E → Prop} {P Q : E → Prop}

/-- A presentation by blocks assigns each event to its unique block.
Surjectivity excludes empty blocks. The comparison is weak, so two
comparable events may still occur in the same factor. -/
structure Ranked (R : E → E → Prop) (P : E → Prop) where
  size : Nat
  block : Subtype P → Fin size
  onto : Function.Surjective block
  ordered : ∀ x y, R x.val y.val → (block x).val ≤ (block y).val

namespace Ranked
open Pasting (Arrow)
variable (A : Ranked R P) (B' : Ranked R Q) (j : ∀ x, Q x → P x)

/-- The inclusion of the chosen events into the larger set. -/
def includeEvent (x : Subtype Q) : Subtype P := ⟨x.val,j x.val x.property⟩

/-- The ordinal map counts blocks so that prefix membership agrees on all retained events. -/
def Counts (u : Arrow A.size B'.size) : Prop :=
  ∀ i hi (x : Subtype Q), (B'.block x).val < u.atV i hi ↔
    (A.block (includeEvent j x)).val < i

end Ranked

/-- The chain consists exactly of the interior prefix cuts of the ranked partition. -/
def RecordsCuts (A : Ranked R P) (F : Levels R P) : Prop :=
  ∀ p, F.has p ↔ ∃ i, 0 < i ∧ i < A.size ∧
    ∀ x, p x = true ↔ ∃ h : P x, (A.block ⟨x,h⟩).val < i

end WeakUnits.Cutting

namespace WeakUnits.Geometry.Subdivision.DiagramTest
open CategoryTheory
open WeakUnits.Cutting (Ranked RecordsCuts)
open WeakUnits.Join (Levels Listed Across)
open WeakUnits.Theta.Support.Ordinal (Active)
noncomputable section

variable {E : Type} {R : E → E → Prop} {P Q U : E → Prop}
  {A : Ranked R P} {D : Ranked R Q} {K : Ranked R U}

/-- For each retained event the new layer lies in the image of the old
layer. An old layer can have empty image if it has no retained event. -/
structure Piece (A : Ranked R P) (D : Ranked R Q) where
  incl : ∀ x, Q x → P x
  ordinal : Pasting.Arrow A.size D.size
  active : Active ordinal
  places : ∀ y : Subtype Q,
    let t := A.block (Ranked.includeEvent incl y)
    ordinal.atV t.val t.isLt.le ≤ (D.block y).val ∧
      (D.block y).val < ordinal.atV (t.val + 1) t.isLt

def Piece.identity (A : Ranked R P) : Piece A A where
  incl _ := id
  ordinal := Pasting.Arrow.ident _
  active := ⟨rfl,rfl⟩
  places _ := ⟨le_rfl,Nat.lt_succ_self _⟩

def Piece.thenMap (u : Piece A D) (v : Piece D K) : Piece A K where
  incl x hx := u.incl x (v.incl x hx)
  ordinal := u.ordinal.comp v.ordinal
  active := by
    obtain ⟨hu,ku⟩ := u.active
    change u.ordinal.atV 0 _ = 0 at hu
    change u.ordinal.atV A.size _ = D.size at ku
    constructor
    · change v.ordinal.atV (u.ordinal.atV 0 _) _ = 0
      exact (congrArg (fun i : Fin (D.size + 1) => v.ordinal.atV i.val (Nat.le_of_lt_succ i.isLt))
        (show (⟨_,Nat.lt_succ_of_le (u.ordinal.bound _ (Nat.zero_le _))⟩ : Fin (D.size + 1)) =
          ⟨0,Nat.succ_pos _⟩ from Fin.ext hu)).trans v.active.1
    · exact (congrArg (fun i : Fin (D.size + 1) => v.ordinal.atV i.val (Nat.le_of_lt_succ i.isLt))
        (show (⟨_,Nat.lt_succ_of_le (u.ordinal.bound _ (Nat.le_refl _))⟩ : Fin (D.size + 1)) =
          ⟨D.size,Nat.lt_succ_self _⟩ from Fin.ext ku)).trans v.active.2
  places y := by
    have h := u.places (Ranked.includeEvent v.incl y)
    have k := v.places y
    exact ⟨(v.ordinal.mono _ _ _ _ h.1).trans k.1,
      k.2.trans_le (v.ordinal.mono _ _ _ _ h.2)⟩

theorem Piece.counts (u : Piece A D) : A.Counts D u.incl u.ordinal := by
  intro i hi y
  have h := u.places y
  constructor
  · intro k
    exact lt_of_not_ge fun l => (not_le.mpr k) ((u.ordinal.mono _ _ hi _ l).trans h.1)
  · intro l
    exact h.2.trans_le (u.ordinal.mono _ _ _ hi l)

/-- Surjectivity onto blocks makes these maps rigid, even for empty slots. -/
instance : Subsingleton (Piece A D) where
  allEq u v := by
    have hle (s t : Piece A D) (i hi) : s.ordinal.atV i hi ≤ t.ordinal.atV i hi := by
      by_contra! h
      obtain ⟨y,hy⟩ := D.onto ⟨_,h.trans_le (s.ordinal.bound i hi)⟩
      have hs : (D.block y).val < s.ordinal.atV i hi := by rw [hy]; exact h
      have ht := (t.counts i hi y).mpr ((s.counts i hi y).mp hs)
      rw [hy] at ht
      exact Nat.lt_irrefl _ ht
    have e := Pasting.Arrow.ext fun i hi => (hle u v i hi).antisymm (hle v u i hi)
    cases u
    cases v
    dsimp only at e
    cases e
    rfl

variable {B : Type} [SmallCategory B]

/-- Assignment of occurrences to slots of base presentations. -/
structure Regions (B : Type) [SmallCategory B] (E : Type) where
  J : B → Type
  occ : ∀ b, J b → E → Prop
  owner : ∀ {b c : B}, (b ⟶ c) → J c → J b
  unit : ∀ b j, owner (𝟙 b) j = j
  mul : ∀ {b c d : B} (f : b ⟶ c) (g : c ⟶ d) j, owner f (owner g j) = owner (f ≫ g) j
  into : ∀ {b c : B} (f : b ⟶ c) j x, occ c j x → occ b (owner f j) x

variable (S : Regions B E) (R : E → E → Prop)

structure Presentation where
  base : B
  layers : ∀ j, Ranked R (S.occ base j)

variable {S R}

structure Map (p q : Presentation S R) where
  base : p.base ⟶ q.base
  top : ∀ j, Piece (p.layers (S.owner base j)) (q.layers j)

theorem Map.ext {p q : Presentation S R} {f g : Map p q} (h : f.base = g.base) : f = g := by
  cases f
  cases g
  dsimp only at h
  cases h
  congr 1
  exact Subsingleton.elim _ _

def Map.one (p : Presentation S R) : Map p p where
  base := 𝟙 _
  top j := by rw [S.unit]; exact Piece.identity _

def Map.compose {p q r : Presentation S R} (f : Map p q) (g : Map q r) : Map p r where
  base := f.base ≫ g.base
  top j := by rw [← S.mul]; exact (f.top _).thenMap (g.top j)

variable (S R)

instance : SmallCategory (Presentation S R) where
  Hom := Map
  id := Map.one
  comp := Map.compose
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc _ _ _)

def collapse : Presentation S R ⥤ B where
  obj p := p.base
  map f := f.base

/-- The order in a fibre is coordinatewise inclusion of ideal chains. -/
def Flags (b : B) := ∀ j, Levels R (S.occ b j)

instance (b : B) : Preorder (Flags S R b) where
  le u v := ∀ j t, (u j).has t → (v j).has t
  le_refl _ _ _ := id
  le_trans _ _ _ h k j t ht := k j t (h j t ht)

/-- An as yet unspecified system of functors between the fibre categories. -/
structure Restrictions where
  change : ∀ {b c : B}, (b ⟶ c) → Flags S R b →o Flags S R c
  unit : ∀ b x, change (𝟙 b) x = x
  mul : ∀ {b c d : B} (f : b ⟶ c) (g : c ⟶ d) x, change g (change f x) = change (f ≫ g) x

variable {S R}

def Restrictions.transport (T : Restrictions S R) {b c : B} (f : b ⟶ c) :
    Flags S R b ⥤ Flags S R c where
  obj x := T.change f x
  map u := homOfLE ((T.change f).monotone (leOfHom u))

def Restrictions.diagram (T : Restrictions S R) : B ⥤ Cat.{0,0} where
  obj b := Cat.of (Flags S R b)
  map f := (T.transport f).toCatHom
  map_id b := congrArg (fun F : Flags S R b ⥤ Flags S R b => F.toCatHom)
    (CategoryTheory.Functor.ext (F := T.transport (𝟙 b)) (G := 𝟭 _) (T.unit b)
      fun _ _ _ => Subsingleton.elim _ _)
  map_comp {b _ d} f g := congrArg (fun F : Flags S R b ⥤ Flags S R d => F.toCatHom)
    (CategoryTheory.Functor.ext (F := T.transport (f ≫ g))
      (G := T.transport f ⋙ T.transport g) (fun x => (T.mul f g x).symm)
      fun _ _ _ => Subsingleton.elim _ _)

/-- The indices of the restricted blocks embed increasingly into the old
indices with image precisely those blocks meeting the finer slot. -/
def DropsEmpty (A : Ranked R P) (D : Ranked R Q) (k : ∀ x, Q x → P x) : Prop :=
  ∃ s : Fin D.size → Fin A.size,
    (∀ i j, s i < s j ↔ i < j) ∧
    (∀ y, s (D.block y) = A.block (Ranked.includeEvent k y)) ∧
    (∀ i, (∃ j, s j = i) ↔ ∃ x : Subtype P, Q x.val ∧ A.block x = i)

variable (S R)

/-- All restriction functors are specified on every chain. They remove
empty blocks, and the isomorphism takes a presentation to its interior
prefixes. For each base arrow the last clause tests unique lifting. -/
theorem subdivision_diagram (h : Listed E) :
    ∃ T : Restrictions S R,
      (∀ {b c : B} (f : b ⟶ c) (x : Flags S R b) j t,
        (T.change f x j).has t ↔
          Across (S.occ c j) t ∧ ∃ s, (x (S.owner f j)).has s ∧
            ∀ z, t z = true ↔ S.occ c j z ∧ s z = true) ∧
      ∃ read : ∀ p : Presentation S R, Flags S R p.base,
        (∀ p j, RecordsCuts (p.layers j) (read p j)) ∧
        (∀ (p : Presentation S R) {c : B} (f : p.base ⟶ c) j,
          ∃ D : Ranked R (S.occ c j),
            RecordsCuts D (T.change f (read p) j) ∧
            DropsEmpty (p.layers (S.owner f j)) D (S.into f j)) ∧
        ∃ e : IsoCat (Presentation S R) (Grothendieck T.diagram),
          e.functor ⋙ Grothendieck.forget T.diagram = collapse S R ∧
          (∀ p, e.functor.obj p = ⟨p.base,read p⟩) ∧
          ∀ (p q : Presentation S R) (f : p.base ⟶ q.base),
            (∃! g : p ⟶ q, (collapse S R).map g = f) ↔
              ∀ j t, (T.change f (read p) j).has t → (read q j).has t := by
  sorry

end
end WeakUnits.Geometry.Subdivision.DiagramTest
