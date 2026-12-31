module
public import Std

@[expose] public section

/-!
# Cubes and the order of three-dimensional replacements

A step is a three-generator in a linear one-hole context. The square relation
below is defined by explicit substitutions into one two-hole context. No local
laws of exchanges are assumed. The order results concern all words of
such actions, including every composable history. A lock at k forbids swaps
between steps k and k+1.
-/
namespace WeakUnits.Orders

universe u
variable {E : Type u} {R : E → E → Prop} {s t : List E}

/-- No event depends on a later one. A word permuting the event list and
satisfying this predicate is a linear extension of a strict order. -/
def Extends (R : E → E → Prop) (w : List E) : Prop :=
  w.Pairwise (fun a b => ¬ R b a)
end WeakUnits.Orders
namespace WeakUnits.Words
variable {G : Type} {R : G → G → G → G → Prop}
/-- Replace the adjacent pair at a specified one-based position using R. -/ inductive Adjacent (R : G → G → G → G → Prop) : Nat → List G → List G → Prop
  | swap (p q : List G) {a b c d : G} (r : R a b c d) :
      Adjacent R (p.length+1) (p ++ a::b::q) (p ++ c::d::q)

/-- A sequence of adjacent replacements avoiding all cuts in K. -/ inductive Locked (R : G → G → G → G → Prop) (K : List Nat) : List G → List G → Prop
  | refl (l : List G) : Locked R K l l
  | one {l k : List G} {i : Nat} : Adjacent R i l k → i ∉ K → Locked R K l k
  | trans {l k m : List G} : Locked R K l k → Locked R K k m → Locked R K l m
end WeakUnits.Words
namespace WeakUnits.Rewriting

/-- Generating boxes with nonempty input and output words over an edge alphabet. -/ structure Rules where
  Edge : Type
  Box : Type
  input : Box → List Edge
  output : Box → List Edge
  positive : ∀ a, input a ≠ []
  coPositive : ∀ a, output a ≠ []
variable {P : Rules}
/-- A finite list of edge labels. -/ abbrev Word (P : Rules) := List P.Edge

/-- A box applied between two unchanged words. -/ structure Step (P : Rules) where
  left : Word P
  rule : P.Box
  right : Word P
namespace Step

/-- The word before the step. -/ def src (a : Step P) : Word P := a.left ++ P.input a.rule ++ a.right
/-- The word after the step. -/ def dst (a : Step P) : Word P := a.left ++ P.output a.rule ++ a.right

/-- Extend a step by unchanged words on both sides. -/ def pad (u v : Word P) (a : Step P) : Step P := ⟨u ++ a.left,a.rule,a.right ++ v⟩
end Step
/-- A list of individual box applications. -/ abbrev History (P : Rules) := List (Step P)

/-- Put the same outside words around each step. -/ def frame (u v : Word P) (l : History P) : History P := l.map (Step.pad u v)
/-- The steps compose from the first word to the last. -/ inductive Run : Word P → History P → Word P → Prop where
  | nil (x : Word P) : Run x [] x
  | cons {x y : Word P} {a : Step P} {l : History P} :
      x = a.src → Run a.dst l y → Run x (a :: l) y
/-- The two sequentializations of a pair of separated boxes.
The gap may be empty. We distinguish the left box from the right
box here. Reversibility is provided by Exchange.symm. -/
def NW (u v w : Word P) (a b : P.Box) : Step P := ⟨u,a,v ++ P.input b ++ w⟩
/-- Apply the right box after the left box. -/ def SE (u v w : Word P) (a b : P.Box) : Step P := ⟨u ++ P.output a ++ v,b,w⟩
/-- Apply the right box before the left box. -/ def NE (u v w : Word P) (a b : P.Box) : Step P := ⟨u ++ P.input a ++ v,b,w⟩
/-- Apply the left box after the right box. -/ def SW (u v w : Word P) (a b : P.Box) : Step P := ⟨u,a,v ++ P.output b ++ w⟩

/-- Exchange equivalence on words. We restrict this relation to actual
runs in each hom set. -/
inductive Exchange : History P → History P → Prop where
  | refl (l : History P) : Exchange l l
  | swap (p q : History P) (u v w : Word P) (a b : P.Box) :
      Exchange (p ++ NW u v w a b :: SE u v w a b :: q)
        (p ++ NE u v w a b :: SW u v w a b :: q)
  | symm {l k : History P} : Exchange l k → Exchange k l
  | trans {l k m : History P} : Exchange l k → Exchange k m → Exchange l m
/-- A history with endpoints and a proof that it runs between them. -/ structure Path (P : Rules) where
  src : Word P
  dst : Word P
  steps : History P
  runs : Run src steps dst
namespace Path
/-- The same source and histories related by disjoint interchanges. -/ def agree (p q : Path P) : Prop := p.src = q.src ∧ Exchange p.steps q.steps
/-- Equivalence of paths under disjoint interchange. -/ def setoid (P : Rules) : Setoid (Path P) where
  r := agree
  iseqv := ⟨fun _ => ⟨rfl,.refl _⟩,fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h e => ⟨h.1.trans e.1,h.2.trans e.2⟩⟩
end Path

/-- Two-arrows as exchange classes of paths. -/ def Cell (P : Rules) := Quotient (Path.setoid P)
namespace Cell

/-- The two-arrow represented by a path. -/ def ofPath (p : Path P) : Cell P := Quotient.mk _ p
end Cell
/-- A wire passes the step untouched from position i to j. -/ def Step.bypass (s : Step P) (i j : Nat) : Prop :=
  (i < s.left.length ∧ j = i) ∨
  ∃ k, i = s.left.length + (P.input s.rule).length + k ∧
       j = s.left.length + (P.output s.rule).length + k

/-- A wire survives the entire history without meeting any box. -/ inductive Unused : History P → Nat → Nat → Prop where
  | nil (n : Nat) : Unused ([] : History P) n n
  | cons {l : History P} {s : Step P} {i j k : Nat} :
      s.bypass i j → Unused l j k → Unused (s::l) i k

/-- There is at least one box and no input wire passes through untouched. -/ def Full (x : Word P) (l : History P) : Prop :=
  l ≠ [] ∧ ∀ i, i < x.length → ∀ j, ¬ Unused l i j
/-- A positive box alphabet over the fixed edge type E. -/ structure Signature (E : Type) where
  Box : Type
  input : Box → List E
  output : Box → List E
  positive : ∀ a, input a ≠ []
  coPositive : ∀ a, output a ≠ []
variable {E : Type}
/-- Package the edge type with its alphabet of boxes. -/ abbrev Signature.rules (A : Signature E) : Rules :=
  ⟨E,A.Box,A.input,A.output,A.positive,A.coPositive⟩
/-- View the boxes of the given rewriting system over its edge type. -/ abbrev Rules.sig (P : Rules) : Signature P.Edge :=
  ⟨P.Box,P.input,P.output,P.positive,P.coPositive⟩
/-- Assign each box a path with the same input and output. -/ structure Fill (A B : Signature E) where
  insert : A.Box → Path B.rules
  src : ∀ a, (insert a).src = A.input a
  dst : ∀ a, (insert a).dst = A.output a
variable {A : Signature P.Edge}
/-- Disjoint union of two box alphabets with common edges. -/ abbrev Signature.sum (A B : Signature E) : Signature E where
  Box := A.Box ⊕ B.Box
  input := Sum.elim A.input B.input
  output := Sum.elim A.output B.output
  positive := by rintro (a|b); exact A.positive _; exact B.positive _
  coPositive := by rintro (a|b); exact A.coPositive _; exact B.coPositive _
/-- Adjoin named slots to the ordinary boxes. -/ abbrev slots (P : Rules) (A : Signature P.Edge) := A.sum P.sig
/-- Every path used for substitution is full. -/ def Fill.Complete (F : Fill A P.sig) : Prop := ∀ i, Full (A.input i) (F.insert i).steps

/-- Read a slot name, ignoring ordinary boxes. -/ def slot {J K : Type} : J ⊕ K → Option J := Sum.elim some (fun _ => none)

/-- The slot names encountered in order. -/ def holes (l : History (slots P A).rules) : List A.Box := l.filterMap (fun s => slot s.rule)

/-- Each named slot occurs exactly once. -/ def Linear (l : History (slots P A).rules) : Prop :=
  (holes l).Nodup ∧ ∀ i, i ∈ holes l
/-- An ordinary two-arrow in which each distinguished symbol occurs
exactly once. Unselected letters may repeat arbitrarily. -/
structure Context (P : Rules) (A : Signature P.Edge) where
  cell : Cell (slots P A).rules
  valid : ∃ p, cell = Cell.ofPath p ∧ Linear p.steps
namespace Context

/-- The linear context represented by a path. -/ def ofPath (p : Path (slots P A).rules) (h : Linear p.steps) : Context P A :=
  ⟨Cell.ofPath p,p,rfl,h⟩
end Context
variable {I : Type}
/-- The exterior edge boundaries are common to the two full sides.
False selects the source and true selects the target. -/
structure Three (P : Rules) where
  shape : Signature P.Edge
  side : Bool → Fill shape P.sig
  full : ∀ b, (side b).Complete
namespace Three
variable (Z : Three P) (z : I → Z.shape.Box)
/-- One slot with the exterior boundary of each chosen three-generator. -/ abbrev arity : Signature P.Edge where
  Box := I
  input i := Z.shape.input (z i)
  output i := Z.shape.output (z i)
  positive i := Z.shape.positive (z i)
  coPositive i := Z.shape.coPositive (z i)
end Three

/-- A family of replacements in a single linear context. -/ structure Cube (Z : Three P) (I : Type) where
  rule : I → Z.shape.Box
  ctx : Context P (Z.arity rule)
/-- One replacement as a one-dimensional cube. -/ abbrev Action (Z : Three P) := Cube Z Unit
/-- Two independent replacements as a square. -/ abbrev Square (Z : Three P) := Cube Z Bool
/-- A pair indexed by the two truth values. -/ def duo {α : Type} (a b : α) : Bool → α
  | false => a
  | true => b
end WeakUnits.Rewriting
namespace WeakUnits.Rewriting.Syntax
variable {P : Rules} {Z : Three P} {I : Type}

/-- At coordinate i leave a single open hole. Every other coordinate
is replaced by its indicated side. -/
noncomputable def insert (C : Cube Z I) (s : I → Bool) (i : I)
    (r : I ⊕ P.Box) : History (slots P (Z.arity (fun _ : Unit => C.rule i))).rules := by
  classical
  exact match r with
  | .inr b => [⟨[],.inr b,[]⟩]
  | .inl j => if j = i then [⟨[],.inl (),[]⟩] else
      ((Z.side (s j)).insert (C.rule j)).steps.map (fun a => ⟨a.left,.inr a.rule,a.right⟩)

/-- Fill all slots except the one in the given direction at the specified corner. -/ noncomputable def project (C : Cube Z I) (s : I → Bool) (i : I)
    (l : History (slots P (Z.arity C.rule)).rules) :=
  l.flatMap fun a => (insert C s i a.rule).map (Step.pad a.left a.right)

/-- The given action is the edge of this cube at the prescribed corner and direction. -/ def Edge (C : Cube Z I) (s : I → Bool) (i : I) (a : Action Z) : Prop :=
  ∃ p : Path (slots P (Z.arity C.rule)).rules, C.ctx.cell = Cell.ofPath p ∧
    ∃ (q : Path (slots P (Z.arity (fun _ : Unit => C.rule i))).rules) (ok : Linear q.steps),
      a = ⟨fun _ => C.rule i,Context.ofPath q ok⟩ ∧ q.src = p.src ∧ q.steps = project C s i p.steps

/-- The two signed actions occur at a common corner of a square. -/ def Pair (a : Action Z) (u : Bool) (b : Action Z) (v : Bool) : Prop :=
  ∃ C : Square Z, Edge C (duo u v) false a ∧ Edge C (duo u v) true b

/-- Two successive actions and the opposite traversal of their exchange square. -/ def ExchangePair (a b c d : Action Z) : Prop :=
  ∃ S : Square Z, Edge S (duo false false) false a ∧ Edge S (duo true false) true b ∧
    Edge S (duo false false) true c ∧ Edge S (duo false true) false d
/-- Pairwise compatibility at the prescribed signs characterizes existence of a unique cube. -/ theorem signed_cube (i : I) (f : I → Action Z) (s : I → Bool) :
    (∀ j k, j ≠ k → Pair (f j) (s j) (f k) (s k)) ↔
    ∃ C : Cube Z I, (∀ j, Edge C s j (f j)) ∧
      ∀ T : Cube Z I, (∀ j, Edge T s j (f j)) → T = C := by sorry
/-- An adjacent exchange determines its opposite pair uniquely. -/ theorem square_unique {a b c d c' d' : Action Z} (h : ExchangePair a b c d)
    (k : ExchangePair a b c' d') : c = c' ∧ d = d' := by sorry
/-- The two three-step braids of square swaps agree whenever the specified exchanges exist. -/ theorem braid {a b c d e f g h i : Action Z}
    (x : ExchangePair a b d e) (y : ExchangePair e c f g) (z : ExchangePair d f h i) :
    ∃ j k l, ExchangePair b c j k ∧ ExchangePair a j h l ∧ ExchangePair l k i g := by sorry
open Words Orders
/-- Prefix cuts as labelled subsets. -/
def prefixes (s : List (Fin n)) (K : List Nat) : List (Fin n → Bool) :=
  K.map fun k i => decide (s.idxOf i < k)
/-- A single order classifies histories, adjacent swaps and the equivalence relations obtained by fixing cuts. -/ theorem event_order (l : List (Action Z)) :
    ∃ (R : Fin l.length → Fin l.length → Prop)
      (H : List (Fin l.length) → List (Action Z) → Prop),
      (∀ i, ¬ R i i) ∧ (∀ i j k, R i j → R j k → R i k) ∧
      H (List.finRange l.length) l ∧
      (∀ k, Locked ExchangePair [] l k ↔ ∃ w, H w k ∧ ∀ v, H v k → v = w) ∧
      (∀ w, (List.finRange l.length).Perm w ∧ Orders.Extends R w ↔
        ∃ k, H w k ∧ ∀ m, H w m → m = k) ∧
      (∀ p q i j k, H (p ++ i::j::q) k →
        ((∃ m, H (p ++ j::i::q) m ∧ Adjacent ExchangePair (p.length+1) k m) ↔
          ¬ R i j ∧ ¬ R j i)) ∧
      (∀ s t k m K, H s k → H t m →
        (Locked ExchangePair K k m ↔ prefixes s K = prefixes t K)) := by sorry
/-- A factor is the class of a nonempty string under square exchanges.
The cuts count the actions preceding each internal division. -/
def orbit (l : List (Action Z)) := Locked ExchangePair [] l

/-- Split into nonempty blocks at the prescribed cuts and record each block up to exchange. -/ inductive SplitAt : List (Action Z) → List Nat → List (List (Action Z) → Prop) → Prop
  | one {l : List (Action Z)} (h : l ≠ []) : SplitAt l [] [orbit l]
  | more {l k : List (Action Z)} {K p} (h : l ≠ []) (t : SplitAt k K p) :
      SplitAt (l ++ k) (l.length :: K.map (l.length + ·)) (orbit l :: p)

/-- An exchange-equivalent history realizes the given list of factors. -/ def decomposes (l : List (Action Z)) (p : List (List (Action Z) → Prop)) :=
  ∃ k K, orbit l k ∧ SplitAt k K p

/-- Both decompositions use a common history and the first set of cuts is a sublist of the second. -/ def refines (l : List (Action Z)) (p q : List (List (Action Z) → Prop)) :=
  ∃ k K L, orbit l k ∧ SplitAt k K p ∧ SplitAt k L q ∧ K.Sublist L

/-- A strictly increasing chain of proper nonempty ideals. -/ def flags {n : Nat} (R : Fin n → Fin n → Prop) (D : List (Fin n → Bool)) :=
  D.Pairwise (fun p q => (∀ i, p i = true → q i = true) ∧ p ≠ q) ∧
    ∀ p ∈ D, (∀ i j, R i j → p j = true → p i = true) ∧ (∃ i, p i = true) ∧ ∃ j, p j = false

/-- The factor list is read from the given chain of prefixes of a tracked history. -/ def reads {n : Nat} (H : List (Fin n) → List (Action Z) → Prop)
    (p : List (List (Action Z) → Prop)) (D : List (Fin n → Bool)) :=
  ∃ w k K, H w k ∧ SplitAt k K p ∧ prefixes w K = D

/-- One order gives the histories, the adjacent exchanges and all
factorizations with their refinement order. For a composable input
word every nonempty block determines both endpoints. -/
theorem factor_order (l : List (Action Z)) :
    ∃ (R : Fin l.length → Fin l.length → Prop)
      (H : List (Fin l.length) → List (Action Z) → Prop),
      (∀ i, ¬ R i i) ∧ (∀ i j k, R i j → R j k → R i k) ∧
      (l = [] ↔ ∀ _ : Fin l.length, False) ∧ H (List.finRange l.length) l ∧
      (∀ w k, H w k → orbit l k ∧ (List.finRange l.length).Perm w ∧ Orders.Extends R w) ∧
      (∀ k, orbit l k ↔ ∃ w, H w k ∧ ∀ v, H v k → v = w) ∧
      (∀ w, (List.finRange l.length).Perm w ∧ Orders.Extends R w ↔
        ∃ k, H w k ∧ ∀ m, H w m → m = k) ∧
      (∀ s t i j k, H (s ++ i::j::t) k →
        ((∃ m, H (s ++ j::i::t) m ∧ Adjacent ExchangePair (s.length+1) k m) ↔
          ¬ R i j ∧ ¬ R j i)) ∧
      (∀ p D, reads H p D → decomposes l p ∧ flags R D ∧ (p = [orbit l] ↔ D = [])) ∧
      (∀ p, decomposes l p ↔ ∃ D, reads H p D ∧ ∀ F, reads H p F → F = D) ∧
      (l ≠ [] → ∀ D, flags R D ↔ ∃ p, reads H p D ∧ ∀ q, reads H q D → q = p) ∧
      (∀ p q D F, reads H p D → reads H q F → (refines l p q ↔ D.Sublist F)) := by sorry

/-- A square exchange also interchanges the occurrence names. -/ def crossing {I : Type} (a b c d : I × Action Z) :=
  ExchangePair a.2 b.2 c.2 d.2 ∧ a.1 = d.1 ∧ b.1 = c.1

/-- Propagate the original occurrence indices across a sequence of swaps. -/ def tracks (l : List (Action Z)) (w : List (Fin l.length)) (k : List (Action Z)) :=
  ∃ t, Locked crossing [] ((List.finRange l.length).zip l) t ∧
    t.map Prod.snd = k ∧ t.map Prod.fst = w

/-- An occurrence precedes another in every tracked history. -/ def earlier (l : List (Action Z)) (i j : Fin l.length) :=
  ∀ w k, tracks l w k → w.idxOf i < w.idxOf j

/-- Transport each tracked history by the indicated map on occurrences. -/ def Carries (l k : List (Action Z)) (f : Fin l.length → Fin k.length) :=
  ∀ w m, tracks l w m → tracks k (w.map f) m

/-- Changing the initial history induces a coherent isomorphism of orders that transports histories and chains of cuts. -/
theorem change_history {l k : List (Action Z)} (h : orbit l k) :
    ∃ f : Fin l.length → Fin k.length, Carries l k f ∧
      (∀ g, Carries l k g → g = f) ∧
      (∃ g, Carries k l g ∧ (∀ i, g (f i) = i) ∧ ∀ j, f (g j) = j) ∧
      (∀ i j, earlier k (f i) (f j) ↔ earlier l i j) ∧
      (∀ w m, tracks l w m ↔ tracks k (w.map f) m) ∧
      (∀ p D, reads (tracks k) p D ↔ reads (tracks l) p (D.map (fun v => v ∘ f))) ∧
      ∀ m g u, Carries k m g → Carries l m u → g ∘ f = u := by sorry

end WeakUnits.Rewriting.Syntax
