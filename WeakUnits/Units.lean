module
public import Std

@[expose] public section

/-!
# Recovering identities after taking components

This file works with equivalence relations on parallel arrows. The relation
can express equality of components without a choice of representatives.
In the recognition result the source carries no designated unit.
-/

namespace WeakUnits.Units

universe u v w z

/-- A many-object multiplication, associative up to a specified congruence. -/
structure System (O : Type u) (A : O → O → Type v) where
  rel : ∀ x y, Setoid (A x y)
  mul : ∀ {x y z}, A x y → A y z → A x z
  respects : ∀ {x y z} {a a' : A x y} {b b' : A y z},
    (rel x y).r a a' → (rel y z).r b b' → (rel x z).r (mul a b) (mul a' b')
  assoc : ∀ {x y z t} (a : A x y) (b : A y z) (c : A z t),
    (rel x t).r (mul (mul a b) c) (mul a (mul b c))

variable {O : Type u} {A : O → O → Type v} (S : System O A) {x : O}

/-- Left and right action as the identity modulo the specified relation. -/
def Acts (e : A x x) : Prop :=
  (∀ {y} (a : A x y), (S.rel x y).r (S.mul e a) a) ∧
  (∀ {y} (a : A y x), (S.rel y x).r (S.mul a e) a)

/-- Idempotence and surjectivity of both translations on equivalence classes. -/
def Weak (e : A x x) : Prop :=
  (S.rel x x).r (S.mul e e) e ∧
  (∀ {y} (a : A x y), ∃ b, (S.rel x y).r (S.mul e b) a) ∧
  (∀ {y} (a : A y x), ∃ b, (S.rel y x).r (S.mul b e) a)

/-- The component criterion needs only surjectivity, even for non-singleton classes. -/
theorem weak_iff (e : A x x) : Weak S e ↔ Acts S e := by
  constructor
  · rintro ⟨ee, l, r⟩
    constructor
    · intro y a
      obtain ⟨b, h⟩ := l a
      have step := S.respects ee ((S.rel x y).refl b)
      exact (S.rel x y).trans (S.respects ((S.rel x x).refl e) ((S.rel x y).symm h))
        ((S.rel x y).trans ((S.rel x y).symm (S.assoc e e b)) ((S.rel x y).trans step h))
    · intro y a
      obtain ⟨b, h⟩ := r a
      have step := S.respects ((S.rel y x).refl b) ee
      exact (S.rel y x).trans (S.respects ((S.rel y x).symm h) ((S.rel x x).refl e))
        ((S.rel y x).trans (S.assoc b e e) ((S.rel y x).trans step h))
  · rintro ⟨l, r⟩
    exact ⟨l e, fun a => ⟨a, l a⟩, fun a => ⟨a, r a⟩⟩

/-- All possible units lie in the same component. -/
theorem unique {e f : A x x} (he : Weak S e) (hf : Weak S f) :
    (S.rel x x).r e f :=
  (S.rel x x).trans ((S.rel x x).symm (((weak_iff S f).mp hf).2 e))
    (((weak_iff S e).mp he).1 f)

variable {O' : Type w} {A' : O' → O' → Type z} (T : System O' A')

/-- A multiplicative labelling inducing bijections of all hom sets of classes. -/
structure Labelling (f : O → O') where
  map : ∀ {x y}, A x y → A' (f x) (f y)
  faithful : ∀ {x y} (a b : A x y), (T.rel (f x) (f y)).r (map a) (map b) ↔ (S.rel x y).r a b
  full : ∀ {x y} (b : A' (f x) (f y)), ∃ a : A x y, (T.rel (f x) (f y)).r (map a) b
  comp : ∀ {x y t} (a : A x y) (b : A y t),
    (T.rel (f x) (f t)).r (map (S.mul a b)) (T.mul (map a) (map b))

/-- Existence and exact detection of weak units over a fixed object.
The target may have objects outside the image. -/
theorem recognize {f : O → O'} (L : Labelling S T f) (x : O)
    (u : A' (f x) (f x)) (hu : Weak T u) :
    (∃ e : A x x, Weak S e) ∧
    ∀ e : A x x, Weak S e ↔ (T.rel (f x) (f x)).r (L.map e) u := by
  have act := (weak_iff T u).mp hu
  have detect (e : A x x) (h : (T.rel (f x) (f x)).r (L.map e) u) : Weak S e := by
    apply (weak_iff S e).mpr
    constructor
    · intro y a
      apply (L.faithful _ _).mp
      have k := T.respects h ((T.rel (f x) (f y)).refl (L.map a))
      exact (T.rel _ _).trans (L.comp e a) ((T.rel _ _).trans k (act.1 _))
    · intro y a
      apply (L.faithful _ _).mp
      have k := T.respects ((T.rel (f y) (f x)).refl (L.map a)) h
      exact (T.rel _ _).trans (L.comp a e) ((T.rel _ _).trans k (act.2 _))
  obtain ⟨a,ha⟩ := L.full (x := x) (y := x) u
  have wa := detect a ha
  refine ⟨⟨a,wa⟩, fun e => ⟨fun he => ?_, detect e⟩⟩
  exact (T.rel _ _).trans ((L.faithful _ _).mpr (unique S he wa)) ha

end WeakUnits.Units
