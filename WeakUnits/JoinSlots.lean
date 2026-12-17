module
public import WeakUnits.JoinCases

@[expose] public section

/-!
# Restriction of level cuts to slots

We work in one ambient event set. A cut supported in a slot is zero off
the slot. Refinement intersects each marked subset with the smaller slot,
drops improper cuts, and takes the image as a set, so equal consecutive
cuts are identified. For finite event sets all these chains are finite.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.Orders
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop}

def Across (P : E → Prop) (p : E → Bool) :=
  (∃ x, P x ∧ p x = true) ∧ (∃ x, P x ∧ p x = false)

structure Levels (R : E → E → Prop) (P : E → Prop) where
  has : (E → Bool) → Prop
  across : ∀ {p}, has p → Across P p
  support : ∀ {p}, has p → ∀ x, p x = true → P x
  ideal : ∀ {p}, has p → ∀ x y, P x → R x y → p y = true → p x = true
  chain : ∀ {p q}, has p → has q → Included p q ∨ Included q p

namespace Levels
theorem ext {f g : Levels R P} (h : ∀ p, f.has p ↔ g.has p) : f = g := by
  cases f
  cases g
  have e := funext fun p => propext (h p)
  dsimp only at e
  cases e
  rfl

def empty (R : E → E → Prop) (P : E → Prop) : Levels R P :=
  ⟨fun _ => False,fun h => h.elim,fun h => h.elim,fun h => h.elim,fun h => h.elim⟩

def whole (f : Face (Subdivision.ideals R)) : Levels R (fun _ => True) where
  has p := ∃ h : ProperIdeal R p, f.has ⟨p,h⟩
  across := by
    rintro p ⟨⟨_,⟨x,hx⟩,⟨y,hy⟩⟩,_⟩
    exact ⟨⟨x,trivial,hx⟩,⟨y,trivial,hy⟩⟩
  support _ _ _ := trivial
  ideal := by
    rintro p ⟨hp,_⟩ x y _
    exact hp.1 x y
  chain := by
    rintro p q ⟨hp,u⟩ ⟨hq,v⟩
    exact f.chain u v

noncomputable def mask (Q : E → Prop) (p : E → Bool) (x : E) : Bool := by
  classical
  exact if Q x then p x else false

theorem mark {p : E → Bool} {x : E} : mask Q p x = true ↔ Q x ∧ p x = true := by
  classical
  by_cases e : Q x <;> simp [mask,e]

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

theorem mono (h : ∀ x, Q x → P x) {f g : Levels R P} (k : ∀ p, f.has p → g.has p) :
    ∀ q, (crop h f).has q → (crop h g).has q := by
  rintro _ ⟨a,p,b,rfl⟩
  exact ⟨a,p,k _ b,rfl⟩

theorem unit (f : Levels R P) : crop (fun x => @id (P x)) f = f := by
  have same (p) (hp : f.has p) : mask P p = p := by
    funext x
    by_cases e : P x
    · simp [mask,e]
    · have d : p x ≠ true := fun a => e (f.support hp x a)
      simp [mask,e,Bool.eq_false_iff.mpr d]
  apply ext
  intro p
  constructor
  · rintro ⟨_,q,h,rfl⟩
    rwa [same q h]
  · exact fun a => ⟨f.across a,p,a,same p a⟩

theorem mul (h : ∀ x, Q x → P x) (k : ∀ x, S x → Q x) (f : Levels R P) :
    crop k (crop h f) = crop (fun x e => h x (k x e)) f := by
  have seq (p) : mask S (mask Q p) = mask S p := by
    funext x
    by_cases e : S x
    · simp [mask,e,k x e]
    · simp [mask,e]
  apply ext
  intro r
  constructor
  · rintro ⟨a,_,⟨_,p,u,rfl⟩,rfl⟩
    exact ⟨a,p,u,(seq p).symm⟩
  · rintro ⟨a,p,u,rfl⟩
    refine ⟨a,mask Q p,⟨?_,p,u,rfl⟩,seq p⟩
    obtain ⟨⟨x,i,v⟩,⟨y,j,w⟩⟩ := a
    exact ⟨⟨x,k _ i,by simpa [mask,k _ i,i] using v⟩,
      ⟨y,k _ j,by simpa [mask,k _ j,j] using w⟩⟩

end Levels

/-- Occurrence sets of the slots of each base object. Every refined
slot has an ancestor and the occurrence inclusions compose. -/
structure Slots (E : Type) (B : Thin) where
  J : B.Obj → Type
  occ : ∀ b, J b → E → Prop
  parent : ∀ {b c}, B.le b c → J c → J b
  unit : ∀ b j, parent (B.refl b) j = j
  mul : ∀ {a b c} (e : B.le a b) (d : B.le b c) j,
    parent e (parent d j) = parent (B.trans e d) j
  incl : ∀ {b c} (e : B.le b c) j x, occ c j x → occ b (parent e j) x

namespace Slots
open Levels
variable {B : Thin} (T : Slots E B) (R : E → E → Prop)

def fibre (b : B.Obj) : Thin where
  Obj := ∀ j, Levels R (T.occ b j)
  le f g := ∀ j p, (f j).has p → (g j).has p
  refl _ _ _ := id
  trans h k j p e := k j p (h j p e)

noncomputable def start (b : B.Obj) : Map (flags (Subdivision.ideals R)) (T.fibre R b) where
  app f j := crop (fun _ _ => True.intro) (whole f)
  mono := by
    intro f g h j
    apply Levels.mono
    rintro p ⟨hp,a⟩
    exact ⟨hp,h _ a⟩

noncomputable def refineMap {b c} (e : B.le b c) :
    Map (T.fibre R b) (T.fibre R c) where
  app f j := crop (T.incl e j) (f (T.parent e j))
  mono h j := Levels.mono (T.incl e j) (h _)

theorem congr_crop {b} (f : (T.fibre R b).Obj) {i j : T.J b} (u : i = j)
    (h : ∀ x, P x → T.occ b i x) (k : ∀ x, P x → T.occ b j x) :
    crop h (f i) = crop k (f j) := by
  subst i
  rfl

noncomputable def diagram : Diagram (flags (Subdivision.ideals R)) B where
  F := T.fibre R
  atBase := T.start R
  up := T.refineMap R
  unit b f := by
    funext j
    exact (T.congr_crop R f (T.unit b j) (T.incl _ j) (fun _ => id)).trans
      (Levels.unit (f j))
  mul e d f := by
    funext j
    exact (Levels.mul (T.incl e (T.parent d j)) (T.incl d j) _).trans
      (T.congr_crop R f (T.mul e d j) _ (T.incl _ j))
  comp d f := by
    funext j
    exact Levels.mul (fun _ _ => True.intro) (T.incl d j) (whole f)
  zero _ _ := empty R _
  least _ _ _ _ a := False.elim a

theorem strictZero : (T.diagram R).StrictZero := by
  intro b c e
  funext j
  apply Levels.ext
  intro p
  constructor
  · rintro ⟨_,_,h,_⟩
    exact False.elim h
  · exact False.elim

theorem comparable_case
    (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (finite : ∃ s : List E, ∀ x, x ∈ s) (pair : ∃ x y, R x y)
    (ord : FiniteOrder B) : Conical (T.diagram R).groth :=
  (T.diagram R).conical ord (.inl (comparable irr tr finite pair))

/-- Discrete upper event orders need no comparable pair if the flattened
base already satisfies the lower-dimensional alternative. -/
theorem flattened_case {E' : Type} (U : Slots E' (T.diagram R).groth) (R' : E' → E' → Prop)
    (first : FiniteOrder B) (second : FiniteOrder (T.diagram R).groth)
    (lower : Contracts (flags (Subdivision.ideals R)) ∨ Contracts B) :
    Conical (U.diagram R').groth :=
  (T.diagram R).flattened (T.strictZero R) _ (U.diagram R') first second lower

end Slots
end WeakUnits.Join
