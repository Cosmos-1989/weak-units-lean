module
public import Std

@[expose] public section

/-!
# Schedules, padded cuts and fixed-boundary composition

Selected results from Sun (hexagon:2612.01452v1). The last two sections concern components.
-/
namespace WeakUnits.Planar
universe u v
variable {A : Type u} {B : Type v}
/-- Boxes A are partitioned into blocks B. Every block has support without gaps,
boxes above one gap are comparable by directed wire paths, and each internal wire
has positive width. -/
structure Diagram (A : Type u) (B : Type v) where
  block : A → B
  wire : A → A → Prop
  covers : A → Nat → Prop
  left : B → Nat
  right : B → Nat
  nonempty : ∀ b, left b < right b
  full : ∀ b i, (left b ≤ i ∧ i < right b) ↔ ∃ x, block x = b ∧ covers x i
  chain : ∀ x y i, x ≠ y → covers x i → covers y i →
    Relation.TransGen wire x y ∨ Relation.TransGen wire y x
  width : ∀ x y, wire x y → ∃ i, covers x i ∧ covers y i
/-- In schedule s every box of b precedes every box of c. -/
def Diagram.Separates (d : Diagram A B) (s : A → Nat) (b c : B) : Prop :=
  ∀ x y, d.block x = b → d.block y = c → s x < s y
/-- One wire schedule for each pair, allowed to depend on the pair. -/
def Diagram.PairwiseContexts (d : Diagram A B) : Prop :=
  ∀ b c, b ≠ c → ∃ s : A → Nat, (∀ x y, d.wire x y → s x < s y) ∧
    (d.Separates s b c ∨ d.Separates s c b)
/-- Pairwise separation suffices, preserving the internal order of every block. -/
theorem simultaneous_iff (d : Diagram A B) (bs : List B) (cover : ∀ b, b ∈ bs)
    (s : A → Nat) (T : Nat) (inj : Function.Injective s)
    (bound : ∀ x, s x < T) (inc : ∀ x y, d.wire x y → s x < s y) :
    d.PairwiseContexts ↔ ∃ t : A → Nat, Function.Injective t ∧
      (∀ x y, d.wire x y → t x < t y) ∧
      (∀ x y, d.block x = d.block y → (t x < t y ↔ s x < s y)) ∧
      (∀ b c, b ≠ c → d.Separates t b c ∨ d.Separates t c b) := by sorry
end WeakUnits.Planar

namespace WeakUnits.Orders
universe u
variable {E : Type u}
/-- No pair occurs in the reverse of R. -/
def Extends (R : E → E → Prop) (w : List E) : Prop :=
  w.Pairwise (fun a b => ¬ R b a)
/-- Selected occurrences form a prefix, possibly empty or full. -/
def Cut (p : E → Bool) (w : List E) : Prop :=
  w.Pairwise (fun a b => p b = true → p a = true)
/-- The condition for a subset to be an ideal of the event order. -/
def Ideal (R : E → E → Prop) (p : E → Bool) : Prop :=
  ∀ a b, R a b → p b = true → p a = true
/-- A nontrivial cut, neither empty nor the full set of events. -/
def ProperIdeal (R : E → E → Prop) (p : E → Bool) : Prop :=
  Ideal R p ∧ (∃ x, p x = true) ∧ (∃ y, p y = false)
/-- Inclusion of the marked subsets. -/
def Included (p q : E → Bool) : Prop := ∀ x, p x = true → q x = true
/-- Realize all ideals of a chain as cuts of one linear extension. -/
theorem realize_chain (R : E → E → Prop) (base : List E) (start : Extends R base)
    (C : List (E → Bool)) (ideals : ∀ p ∈ C, Ideal R p)
    (nested : C.Pairwise (fun p q => ∀ a, p a = true → q a = true)) :
    ∃ w, base.Perm w ∧ Extends R w ∧ ∀ p ∈ C, Cut p w := by sorry
/-- A monotone upper bound for the identity and a constant proper ideal. -/
theorem ideal_contraction [DecidableEq E] (R : E → E → Prop)
    (irr : ∀ x, ¬ R x x) (tr : ∀ a b c, R a b → R b c → R a c)
    (s : List E) (full : ∀ x, x ∈ s) (hs : Extends R s)
    (pair : ∃ x y, R x y) :
    ∃ (fixed : E → Bool) (f : (E → Bool) → E → Bool),
      ProperIdeal R fixed ∧
      (∀ p, ProperIdeal R p → ProperIdeal R (f p) ∧ Included p (f p) ∧ Included fixed (f p)) ∧
      (∀ p q, Included p q → Included (f p) (f q)) := by sorry
/-- A single adjacent transposition with the two names in their original order. -/
inductive Flip (a b : E) : List E → List E → Prop
  | first (q : List E) : Flip a b (a :: b :: q) (b :: a :: q)
  | later {s t : List E} (x : E) : Flip a b s t → Flip a b (x :: s) (x :: t)
end WeakUnits.Orders

namespace WeakUnits.Histories
open WeakUnits.Orders
universe u v w z
variable {E : Type u} {X : Type v} {G : Type w} {B : Type z}
variable {name : X → List E} {A : X → X → Prop}
variable {x y : X}
/-- An executable path in the space of decorated histories. -/
inductive Walk (name : X → List E) (A : X → X → Prop) : Nat → X → X → Prop
  | done (x : X) : Walk name A 0 x x
  | next {n : Nat} {x y z : X} {a b : E}
      (step : A x y) (flip : Flip a b (name x) (name y))
      (rest : Walk name A n y z) : Walk name A (n+1) x z
/-- Reversible deterministic swaps with commuting squares and braid lifts. -/
structure LocalLifts (name : X → List E) (A : X → X → Prop) : Prop where
  reverse : ∀ {s t}, A s t → A t s
  unique : ∀ {s t u}, A s t → A s u → name t = name u → t = u
  square : ∀ {s t u : X} {v : List E} {a b c d},
    Flip a b (name s) (name t) → Flip c d (name t) (name u) →
    Flip c d (name s) v → Flip a b v (name u) →
    A s t → A t u → ∃ r, name r = v ∧ A s r ∧ A r u
  braid : ∀ {s t u z : X} {v w : List E} {a b c d i j},
    Flip a b (name s) (name t) → Flip i j (name t) (name u) → Flip c d (name u) (name z) →
    Flip c d (name s) v → Flip i j v w → Flip a b w (name z) →
    A s t → A t u → A u z → ∃ r k, name r = v ∧ name k = w ∧ A s r ∧ A r k ∧ A k z
variable [DecidableEq E]
/-- Restrict attention to one connected component of decorated histories. -/
structure System (name : X → List E) (A : X → X → Prop) : Prop extends LocalLifts name A where
  paths : ∀ x y, ∃ n, Walk name A n x y
  nodup : ∀ x, (name x).Nodup
/-- Strict precedence in every decorated history. -/
def Common (name : X → List E) (a b : E) : Prop :=
  ∀ x, (name x).idxOf a < (name x).idxOf b
/-- Earlier steps persist. Competing outgoing steps have disjoint nonempty supports. -/
structure Observations (name : X → List E) (A : X → X → Prop)
    (obs : X → List G) (support : G → B → Prop) : Prop where
  stable : ∀ {s t p q a b i}, A s t →
    name s = p ++ a :: b :: q → name t = p ++ b :: a :: q →
    i < p.length → (obs s)[i]? = (obs t)[i]?
  disjoint : ∀ {s t p q a b}, A s t →
    name s = p ++ a :: b :: q → name t = p ++ b :: a :: q →
    ∃ g h, (obs s)[p.length]? = some g ∧ (obs t)[p.length]? = some h ∧
      (∃ box, support g box) ∧ ∀ box, support g box → ¬ support h box
variable {obs : X → List G} {support : G → B → Prop}
/-- Unique realization of each linear extension on the given names. -/
theorem linear_extension_iff (sys : System name A) (base : X) (w : List E) :
    ((name base).Perm w ∧ Extends (Common name) w) ↔
    ∃ x, name x = w ∧ ∀ y, name y = w → y = x := by sorry
/-- The graph of the correspondence between observations and orders. -/
def Corresponds (name : X → List E) (obs : X → List G) (l : List G) (w : List E) : Prop :=
  ∃ x, obs x = l ∧ name x = w
/-- Unmarked histories correspond bijectively to linear extensions. -/
theorem history_correspondence (sys : System name A) (O : Observations name A obs support)
    (base : X) :
    (∀ l, (∃ x, obs x = l) ↔
      ∃ w, Corresponds name obs l w ∧ ∀ w', Corresponds name obs l w' → w' = w) ∧
    (∀ w, ((name base).Perm w ∧ Extends (Common name) w) ↔
      ∃ l, Corresponds name obs l w ∧ ∀ l', Corresponds name obs l' w → l' = l) := by sorry
/-- Exact executability, without supposing the flipped history exists. -/
theorem executable_iff (sys : System name A) {a b : E} {w : List E} (f : Flip a b (name x) w) :
    (∃ y, A x y ∧ name y = w) ↔ ¬ Common name a b ∧ ¬ Common name b a := by sorry
end WeakUnits.Histories

namespace WeakUnits.Padding
/-- No unprotected wire ends at α or starts at β. -/
structure Frame (B W : Type) where
  r : Nat
  α : B
  β : B
  different : α ≠ β
  src : W → B
  dst : W → B
  base : B → Prop
  noIn : ∀ w, dst w ≠ α
  noOut : ∀ w, src w ≠ β
  external : ∀ w, ¬ base (dst w)
  internal : ¬ base β
variable {B W : Type} (F : Frame B W)
/-- The rank is the original box count below a proper cut, including
protected boxes that may disappear in the projection. -/
structure Cut where
  side : B → Prop
  i : Nat
  pos : 0 < i
  proper : i < F.r
  closed : ∀ w, side (F.dst w) → side (F.src w)
  order : side F.β → side F.α
  ground : ∀ b, F.base b → side b
/-- A wire crosses the cut if it has been produced but not consumed. -/
def Cross (s : B → Prop) (w : W) : Prop := s (F.src w) ∧ ¬ s (F.dst w)
/-- Nested old cuts in a pure flag never share an unchanged wire. -/
structure Flag (x y : Cut F) : Prop where
  grows : x.i < y.i
  incl : ∀ b, x.side b → y.side b
  pure : ∀ w, Cross F x.side w → ¬ Cross F y.side w
/-- Only crossing heights are used. -/
structure Slice (B W : Type) where
  side : B → Prop
  h : W → Nat
/-- Midpoint height, in multiples of the reserve D. -/
def M : Nat := 10 * (F.r + 2)
/-- A projected ideal with strictly interior heights. -/
structure Legal (s : Slice B W) : Prop where
  closed : ∀ w, s.side (F.dst w) → s.side (F.src w)
  reserve : ∀ w, 0 < s.h w ∧ s.h w < 2 * M F
/-- At least one unit of padding remains on every persistent wire. -/
structure Before (s t : Slice B W) : Prop where
  incl : ∀ b, s.side b → t.side b
  gap : ∀ w, Cross F s.side w → Cross F t.side w → s.h w < t.h w
/-- A prism edge or a degeneracy at a switch. -/
def Step (s t : Slice B W) : Prop := s = t ∨ Before F s t
/-- Place each cut at the middle of every padded wire. -/
def old (x : Cut F) : Slice B W := ⟨x.side, fun _ => M F⟩
variable {F}
/-- A weak step between two legal projected slices. -/
def Arrow (F : Frame B W) (s t : Slice B W) : Prop := Legal F s ∧ Legal F t ∧ Step F s t
/-- A local system on legal slices, with invertible functorial transport. -/
structure Transport (F : Frame B W) where
  fiber : Slice B W → Type
  act : ∀ {s t}, Arrow F s t → fiber s → fiber t
  inv : ∀ {s t}, Arrow F s t → fiber t → fiber s
  left : ∀ {s t} (a : Arrow F s t) v, inv a (act a v) = v
  right : ∀ {s t} (a : Arrow F s t) v, act a (inv a v) = v
  comp : ∀ {s t u} (a : Arrow F s t) (b : Arrow F t u) (c : Arrow F s u) v,
    act b (act a v) = act c v
/-- A transport around a zigzag of old cuts, pushed to their midpoint heights. -/
inductive Walk (T : Transport F) (x : Cut F) (a : T.fiber (old F x)) :
    (y : Cut F) → T.fiber (old F y) → Prop where
  | nil : Walk T x a x a
  | next {y z : Cut F} {b} : Walk T x a y b → Flag F y z →
      ∀ e : Arrow F (old F y) (old F z), Walk T x a z (T.act e b)
  | prev {y z : Cut F} {b} : Walk T x a y b → Flag F z y →
      ∀ e : Arrow F (old F z) (old F y), Walk T x a z (T.inv e b)
variable (T : Transport F)
/-- Every pulled-back edge loop acts trivially, including loops with reverse edges. -/
theorem null_loop (x : Cut F) {a b : T.fiber (old F x)} (h : Walk T x a x b) : b = a := by sorry
end WeakUnits.Padding

namespace WeakUnits.Fibres
universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}
/-- A binary filler relates two top cells to a possible output in the prescribed fibre. -/
abbrev Fill (X : B → Type v) (P : Fin directions → B → B → B → Prop) :=
  ∀ {i a b c}, P i a b c → X a → X b → X c → Prop
/-- An operation at every allowed boundary, with no values required on unmatched inputs. -/
abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) :=
  ∀ {i a b c}, P i a b c → Y a → Y b → Y c
/-- Associativity and interchange on every typed triple and rectangle, in execution order. -/
def Strict {Y : B → Type v} (m : Ops Y P) : Prop :=
  (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : Y a) (y : Y b) (z : Y c),
    m dc (m ab x y) z = m ae x (m bc y z)) ∧
  (∀ {i j a b c d e f g h k}, i < j →
    ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : Y a) (y : Y b) (z : Y c) (w : Y d),
      m ef (m ab x y) (m cd z w) = m gh (m ac x z) (m bd y w))
/-- One pair of evaluations with connected outputs for each triple and rectangle. -/
def Coherence (R : ∀ b, Setoid (X b)) (F : Fill X P) : Prop :=
  (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : X a) (y : X b) (z : X c),
    ∃ u v l r, F ab x y u ∧ F dc u z l ∧ F bc y z v ∧ F ae x v r ∧ (R f).r l r) ∧
  (∀ {i j a b c d e f g h k}, i < j →
    ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : X a) (y : X b) (z : X c) (w : X d),
      ∃ s t u v l r, F ab x y s ∧ F cd z w t ∧ F ef s t l ∧
        F ac x z u ∧ F bd y w v ∧ F gh u v r ∧ (R k).r l r)
/-- Every filler computes the operation on the two input components. -/
def Computes (R : ∀ b, Setoid (X b)) (F : Fill X P)
    (m : Ops (fun b => Quotient (R b)) P) : Prop :=
  ∀ {i a b c} (p : P i a b c) {x y z}, F p x y z →
    m p (Quotient.mk (R a) x) (Quotient.mk (R b) y) = Quotient.mk (R c) z
/-- Component descent criterion for the algebraic step of Lemma 6.1. -/
theorem descent (R : ∀ b, Setoid (X b)) (F : Fill X P)
    (total : ∀ {i a b c} (p : P i a b c) (x : X a) (y : X b), ∃ z, F p x y z)
    (unique : ∀ {i a b c} (p : P i a b c) {x x' y y' z z'},
      (R a).r x x' → (R b).r y y' → F p x y z → F p x' y' z' → (R c).r z z') :
    Coherence (P := P) R F ↔ ∃ m : Ops (fun b => Quotient (R b)) P,
      Computes (P := P) R F m ∧ Strict (P := P) (Y := fun b => Quotient (R b)) m ∧
      ∀ n : Ops (fun b => Quotient (R b)) P, Computes (P := P) R F n → @n = @m := by sorry
end WeakUnits.Fibres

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
theorem weak_iff (e : A x x) : Weak S e ↔ Acts S e := by sorry
variable {O' : Type w} {A' : O' → O' → Type z} (T : System O' A')
/-- A multiplicative labelling inducing bijections of all hom sets of classes. -/
structure Labelling (f : O → O') where
  map : ∀ {x y}, A x y → A' (f x) (f y)
  faithful : ∀ {x y} (a b : A x y), (T.rel (f x) (f y)).r (map a) (map b) ↔ (S.rel x y).r a b
  full : ∀ {x y} (b : A' (f x) (f y)), ∃ a : A x y, (T.rel (f x) (f y)).r (map a) b
  comp : ∀ {x y t} (a : A x y) (b : A y t),
    (T.rel (f x) (f t)).r (map (S.mul a b)) (T.mul (map a) (map b))
/-- Lift and detect units without requiring surjectivity on objects. -/
theorem recognize {f : O → O'} (L : Labelling S T f) (x : O)
    (u : A' (f x) (f x)) (hu : Weak T u) :
    (∃ e : A x x, Weak S e) ∧
    ∀ e : A x x, Weak S e ↔ (T.rel (f x) (f x)).r (L.map e) u := by sorry
end WeakUnits.Units
