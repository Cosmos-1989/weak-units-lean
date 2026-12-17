module

public import Std

@[expose] public section

/-!
# The algebraic localization test (Section 13)

The index n here denotes degree n + 1. In particular the first fibre group
may be noncommutative. A path acts by transport, with the laws of the path
groupoid required only on the induced maps. The left comparison is tested
on free classes, with no coherent choice of path across different spheres.
The right homotopy supplies one path per vertex valid for every sphere.

The representation of free classes by finite poset tests, construction of
diagram spans, realization of the relative functors, and the theorem relating
Rezk nerves to localization are separate geometric inputs.
-/

namespace WeakUnits.Localization

universe u v w z t

/-- Groups in positive degrees. -/
structure GroupData where
  carrier : Type v
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one

/-- The part of the fundamental groupoid action needed for the test. The
arrows may be actual paths. The action, rather than path concatenation itself,
must be strictly functorial. -/
structure System (A : Type u) where
  path : A → A → Type v
  refl : ∀ a, path a a
  rev : ∀ {a b}, path a b → path b a
  join : ∀ {a b c}, path a b → path b c → path a c
  pi : A → Nat → GroupData.{v}
  act : ∀ {a b}, path a b → ∀ n, (pi a n).carrier → (pi b n).carrier
  act_refl : ∀ a n x, act (refl a) n x = x
  act_join : ∀ {a b c} (p : path a b) (q : path b c) n x,
    act (join p q) n x = act q n (act p n x)
  act_back : ∀ {a b} (p : path a b) n x, act (rev p) n (act p n x) = x
  act_forth : ∀ {a b} (p : path a b) n y, act p n (act (rev p) n y) = y
  act_one : ∀ {a b} (p : path a b) n, act p n (pi a n).one = (pi b n).one
  act_mul : ∀ {a b} (p : path a b) n x y,
    act p n ((pi a n).mul x y) = (pi b n).mul (act p n x) (act p n y)

variable {A : Type u} {B : Type w}

/-- A map on vertices, paths, and positive degree groups, compatible with
changes of base point. Preservation of inverses is not needed as an input. -/
structure Map (X : System.{u,v} A) (Y : System.{w,z} B) where
  obj : A → B
  onPath : ∀ {a b}, X.path a b → Y.path (obj a) (obj b)
  push : ∀ a n, (X.pi a n).carrier → (Y.pi (obj a) n).carrier
  push_one : ∀ a n, push a n (X.pi a n).one = (Y.pi (obj a) n).one
  push_mul : ∀ a n x y,
    push a n ((X.pi a n).mul x y) = (Y.pi (obj a) n).mul (push a n x) (push a n y)
  natural : ∀ {a b} (p : X.path a b) n x,
    push b n (X.act p n x) = Y.act (onPath p) n (push a n x)

variable {X : System.{u,v} A} {Y : System.{w,z} B}

/-- Two based classes are freely equivalent when some path transports one
to the other. This formulation retains the loop action in degree one. -/
def System.Free (S : System A) {a b : A} (n : Nat)
    (x : (S.pi a n).carrier) (y : (S.pi b n).carrier) : Prop :=
  ∃ p : S.path a b, S.act p n x = y

/-- Components are the quotient of vertices by paths. -/
def System.components (S : System A) := Quot (fun a b => Nonempty (S.path a b))

def Map.piZero (F : Map X Y) : X.components → Y.components :=
  Quot.lift (fun a => Quot.mk (fun b c => Nonempty (Y.path b c)) (F.obj a))
    (by rintro a b ⟨p⟩; exact Quot.sound ⟨F.onPath p⟩)

/-- The weaker left comparison only remembers free homotopies. -/
def FreeComparison (F : Map X Y) (Q : Map Y X) : Prop :=
  ∀ a n (x : (X.pi a n).carrier), X.Free n x (Q.push (F.obj a) n (F.push a n x))

/-- One path per target vertex, independent of the class and degree. -/
def RightHomotopy (F : Map X Y) (Q : Map Y X) : Prop :=
  ∀ b, ∃ p : Y.path b (F.obj (Q.obj b)), ∀ n y,
    Y.act p n y = F.push (Q.obj b) n (Q.push b n y)

/-- Isomorphisms in the components and all positive degrees. -/
def Detected (F : Map X Y) : Prop :=
  (Function.Injective F.piZero ∧ Function.Surjective F.piZero) ∧
  ∀ a n, Function.Injective (F.push a n) ∧ Function.Surjective (F.push a n)

variable (F : Map X Y) (Q : Map Y X)

/-- Point tests suffice for the component comparison. -/
theorem components_bijective
    (left : ∀ a, Nonempty (X.path a (Q.obj (F.obj a))))
    (right : ∀ b, Nonempty (Y.path b (F.obj (Q.obj b)))) :
    Function.Injective F.piZero ∧ Function.Surjective F.piZero := by
  have l : Function.LeftInverse Q.piZero F.piZero := by
    intro x
    exact Quot.inductionOn x (fun a => (Quot.sound (left a)).symm)
  have r : Function.RightInverse Q.piZero F.piZero := by
    intro y
    exact Quot.inductionOn y (fun b => (Quot.sound (right b)).symm)
  exact ⟨l.injective, r.surjective⟩

/-- A freely null class is based null, even when its comparison path
has nontrivial monodromy. -/
theorem free_null {a b : A} {n : Nat} {x : (X.pi a n).carrier}
    (h : X.Free n x (X.pi b n).one) : x = (X.pi a n).one := by
  obtain ⟨p, hp⟩ := h
  exact (X.act_back p n x).symm.trans
    ((congrArg (X.act (X.rev p) n) hp).trans (X.act_one (X.rev p) n))

/-- Injectivity requires only a free comparison on the source. Apply it to
the difference of two classes, not to the two classes separately. -/
theorem positive_injective (left : FreeComparison F Q) (a : A) (n : Nat) :
    Function.Injective (F.push a n) := by
  intro x y eq
  let G := X.pi a n
  have ker : F.push a n (G.mul (G.inv x) y) = (Y.pi (F.obj a) n).one := by
    rw [F.push_mul, ← eq, ← F.push_mul, G.inv_mul, F.push_one]
  have h := left a n (G.mul (G.inv x) y)
  rw [ker, Q.push_one] at h
  have e := free_null h
  have eq' := congrArg (G.mul x) e
  change G.mul x (G.mul (G.inv x) y) = G.mul x G.one at eq'
  rw [← G.assoc, G.mul_inv, G.one_mul, G.mul_one] at eq'
  exact eq'.symm

/-- Transport along any loop is an automorphism, with inverse given by
transport along the reversed loop. -/
theorem loop_automorphism {a : A} (p : X.path a a) (n : Nat) :
    Function.Injective (X.act p n) ∧ Function.Surjective (X.act p n) ∧
    ∀ x y, X.act p n ((X.pi a n).mul x y) =
      (X.pi a n).mul (X.act p n x) (X.act p n y) := by
  have l : Function.LeftInverse (X.act (X.rev p) n) (X.act p n) := X.act_back p n
  have r : Function.RightInverse (X.act (X.rev p) n) (X.act p n) := X.act_forth p n
  exact ⟨l.injective, r.surjective, X.act_mul p n⟩

/-- Postcomposition of the transported candidate inverse with F is exactly
transport along a loop. The two base-point choices need not coincide. -/
theorem monodromy (a : A) (p : X.path a (Q.obj (F.obj a)))
    (q : Y.path (F.obj a) (F.obj (Q.obj (F.obj a))))
    (hq : ∀ n y, Y.act q n y = F.push (Q.obj (F.obj a)) n (Q.push (F.obj a) n y))
    (n : Nat) (y : (Y.pi (F.obj a) n).carrier) :
    F.push a n (X.act (X.rev p) n (Q.push (F.obj a) n y)) =
      Y.act (Y.join q (F.onPath (X.rev p))) n y := by
  rw [Y.act_join, hq, F.natural]

theorem positive_surjective (right : RightHomotopy F Q)
    (a : A) (p : X.path a (Q.obj (F.obj a))) (n : Nat) :
    Function.Surjective (F.push a n) := by
  obtain ⟨q, hq⟩ := right (F.obj a)
  let loop := Y.join q (F.onPath (X.rev p))
  intro z
  obtain ⟨y, e⟩ := (loop_automorphism loop n).2.1 z
  exact ⟨X.act (X.rev p) n (Q.push (F.obj a) n y), (monodromy F Q a p q hq n y).trans e⟩

/-- The algebraic comparison at any fixed level of a relative nerve. -/
theorem comparison (left : FreeComparison F Q) (right : RightHomotopy F Q) :
    Detected F := by
  have l (a : A) : Nonempty (X.path a (Q.obj (F.obj a))) := by
    obtain ⟨p, _⟩ := left a 0 (X.pi a 0).one
    exact ⟨p⟩
  have r (b : B) : Nonempty (Y.path b (F.obj (Q.obj b))) := by
    obtain ⟨p, _⟩ := right b
    exact ⟨p⟩
  refine ⟨components_bijective F Q l r, ?_⟩
  intro a n
  obtain ⟨p⟩ := l a
  exact ⟨positive_injective F Q left a n, positive_surjective F Q right a p n⟩

/-- A collection of test classes meeting every free homotopy class. In the
application, an index includes the choice of finite poset presentation and
a map from its nerve. Its base point is not prescribed. -/
structure Tests (S : System.{u,v} A) where
  index : Nat → Type t
  base : ∀ n, index n → A
  sample : ∀ n (i : index n), (S.pi (base n i) n).carrier
  dense : ∀ a n (x : (S.pi a n).carrier), ∃ i, S.Free n x (sample n i)

/-- The comparison on each test may be a span with an independently chosen
middle class and independent base-point paths. No naturality in the test
index is required. -/
def TestSpans (T : Tests X) : Prop :=
  ∀ n (i : T.index n), ∃ (c : A) (z : (X.pi c n).carrier),
    X.Free n z (T.sample n i) ∧
    X.Free n z (Q.push (F.obj (T.base n i)) n (F.push (T.base n i) n (T.sample n i)))

theorem System.Free.symm {a b : A} {n : Nat} {x : (X.pi a n).carrier}
    {y : (X.pi b n).carrier} (h : X.Free n x y) : X.Free n y x := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨X.rev p, X.act_back p n x⟩

theorem System.Free.trans {a b c : A} {n : Nat} {x : (X.pi a n).carrier}
    {y : (X.pi b n).carrier} {z : (X.pi c n).carrier}
    (h : X.Free n x y) (k : X.Free n y z) : X.Free n x z := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  exact ⟨X.join p q, X.act_join p q n x⟩

theorem Map.preserves_free {a b : A} {n : Nat} {x : (X.pi a n).carrier}
    {y : (X.pi b n).carrier} (h : X.Free n x y) :
    Y.Free n (F.push a n x) (F.push b n y) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨F.onPath p, (F.natural p n x).symm⟩

/-- Transport the span from a test representative to an arbitrary based
class. Both the representative's base point and the path to it can vary. -/
theorem free_of_spans (T : Tests X) (spans : TestSpans F Q T) :
    FreeComparison F Q := by
  intro a n x
  obtain ⟨i, h⟩ := T.dense a n x
  obtain ⟨c, z, l, r⟩ := spans n i
  exact ((h.trans l.symm).trans r).trans (Q.preserves_free (F.preserves_free h.symm))

/-- Free test spans on the source and a single homotopy on the target
suffice for bijectivity on components and all the based homotopy groups. -/
theorem comparison_of_spans (T : Tests X) (spans : TestSpans F Q T)
    (right : RightHomotopy F Q) : Detected F :=
  comparison F Q (free_of_spans F Q T spans) right

/-! ## Weak arrows in a comparison diagram

An index can be a pair (j, i) with i in the string [k]. Pick as tested
edges exactly the arrows in the j-direction. No conditions on the arrows
of the string itself enter the transfer.
-/

/-- The three implications of two-out-of-three, with execution-order composition. -/
structure WeakArrows (C : Type u) where
  hom : C → C → Type v
  comp : ∀ {a b c}, hom a b → hom b c → hom a c
  weak : ∀ {a b}, hom a b → Prop
  closed : ∀ {a b c} {f : hom a b} {g : hom b c}, weak f → weak g → weak (comp f g)
  first : ∀ {a b c} {f : hom a b} {g : hom b c}, weak g → weak (comp f g) → weak f
  second : ∀ {a b c} {f : hom a b} {g : hom b c}, weak f → weak (comp f g) → weak g

/-- A pointwise weak leg of a comparison span transfers the weak-arrow
condition from one diagram to the other in either direction. -/
theorem transfer {C : Type u} {I : Type w} (W : WeakArrows C) (E : I → I → Type t)
    (M L : I → C)
    (mid : ∀ {i j}, E i j → W.hom (M i) (M j))
    (side : ∀ {i j}, E i j → W.hom (L i) (L j))
    (leg : ∀ i, W.hom (M i) (L i))
    (pointwise : ∀ i, W.weak (leg i))
    (natural : ∀ {i j} (e : E i j), W.comp (mid e) (leg j) = W.comp (leg i) (side e)) :
    (∀ {i j} (e : E i j), W.weak (mid e)) ↔ (∀ {i j} (e : E i j), W.weak (side e)) := by
  constructor
  · intro h i j e
    apply W.second (pointwise i)
    rw [← natural e]
    exact W.closed (h e) (pointwise j)
  · intro h i j e
    apply W.first (pointwise j)
    rw [natural e]
    exact W.closed (pointwise i) (h e)

/-! ## A nontrivial action

This algebraic example rules out replacing "automorphism" by "identity"
in the argument for positive degree surjectivity. The two maps are identities
but the chosen path on the source acts by swapping two coordinates.
-/
namespace Swap

def group : GroupData where
  carrier := Bool × Bool
  one := (false, false)
  mul x y := (xor x.1 y.1, xor x.2 y.2)
  inv x := x
  assoc := by intros; simp
  one_mul := by intros; simp
  mul_one := by intros; simp
  inv_mul := by intros; simp
  mul_inv := by intros; simp

def action (p : Bool) (x : Bool × Bool) := if p then (x.2, x.1) else x

def system : System Unit where
  path _ _ := Bool
  refl _ := false
  rev p := p
  join p q := xor p q
  pi _ _ := group
  act p _ x := action p x
  act_refl := by intros; rfl
  act_join := by intros a b c p q n x; cases p <;> cases q <;> rfl
  act_back := by intros a b p n x; cases p <;> rfl
  act_forth := by intros a b p n x; cases p <;> rfl
  act_one := by intros a b p n; cases p <;> rfl
  act_mul := by intros a b p n x y; cases p <;> rfl

def ident : Map system system where
  obj a := a
  onPath p := p
  push _ _ x := x
  push_one := by intros; rfl
  push_mul := by intros; rfl
  natural := by intros; rfl

theorem test_hypotheses : FreeComparison ident ident ∧ RightHomotopy ident ident := by
  constructor
  · intro a n x
    exact ⟨false, rfl⟩
  · intro b
    exact ⟨false, fun _ _ => rfl⟩

theorem nontrivial (n : Nat) :
    ∃ p : system.path () (ident.obj (ident.obj ())),
      ∃ x : (system.pi () n).carrier,
        ident.push () n (system.act (system.rev p) n (ident.push () n x)) ≠ x := by
  exact ⟨true, (false, true), by change (true, false) ≠ (false, true); decide⟩

end Swap

/-- Correct the candidate inverse by the reverse of the monodromy loop.
The resulting function is a two-sided inverse, and so is automatically
multiplicative. The test path p may be chosen independently of q. -/
theorem corrected_inverse (left : FreeComparison F Q)
    (a : A) (p : X.path a (Q.obj (F.obj a)))
    (q : Y.path (F.obj a) (F.obj (Q.obj (F.obj a))))
    (hq : ∀ n y, Y.act q n y = F.push (Q.obj (F.obj a)) n (Q.push (F.obj a) n y))
    (n : Nat) :
    let loop := Y.join q (F.onPath (X.rev p))
    let g := fun y => X.act (X.rev p) n (Q.push (F.obj a) n (Y.act (Y.rev loop) n y))
    Function.LeftInverse g (F.push a n) ∧ Function.RightInverse g (F.push a n) ∧
      ∀ x y, g ((Y.pi (F.obj a) n).mul x y) = (X.pi a n).mul (g x) (g y) := by
  intro loop g
  have right : Function.RightInverse g (F.push a n) := by
    intro y
    exact (monodromy F Q a p q hq n (Y.act (Y.rev loop) n y)).trans (Y.act_forth loop n y)
  have inj := positive_injective F Q left a n
  refine ⟨fun x => inj (right (F.push a n x)), right, ?_⟩
  intro x y
  apply inj
  rw [F.push_mul, right x, right y]
  exact right _

end WeakUnits.Localization
