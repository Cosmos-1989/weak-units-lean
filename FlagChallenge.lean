module
public import Std

@[expose] public section
/-!
# Simultaneous substitution with new generators
Every named subfamily can be evaluated over any new set of boxes on
the given graph. Exchange is allowed independently inside the fillings
and in the order of the context steps.
-/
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
/-- Extend a step by unchanged words on both sides. -/
def pad (u v : Word P) (a : Step P) : Step P := ⟨u ++ a.left,a.rule,a.right ++ v⟩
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
/-- A wire passes the step untouched from position i to j. -/ def Step.bypass (s : Step P) (i j : Nat) : Prop :=
  (i < s.left.length ∧ j = i) ∨
  ∃ k, i = s.left.length + (P.input s.rule).length + k ∧
       j = s.left.length + (P.output s.rule).length + k

/-- A wire survives the entire history without meeting any box. -/
inductive Unused : History P → Nat → Nat → Prop where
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
/-- Every path used for substitution is full. -/
def Fill.Complete (F : Fill A P.sig) : Prop := ∀ i, Full (A.input i) (F.insert i).steps

/-- Read a slot name, ignoring ordinary boxes. -/ def slot {J K : Type} : J ⊕ K → Option J := Sum.elim some (fun _ => none)

/-- The slot names encountered in order. -/
def holes (l : History (slots P A).rules) : List A.Box := l.filterMap (fun s => slot s.rule)

/-- Each named slot occurs exactly once. -/ def Linear (l : History (slots P A).rules) : Prop :=
  (holes l).Nodup ∧ ∀ i, i ∈ holes l

namespace Connections

/-- The input positions in the interval consumed by a step, indexed
from the left starting at zero. -/
def Enters (s : Step P) (i j : Nat) :=
  i = s.left.length + j ∧ j < (P.input s.rule).length

/-- Trace an input wire forward to a box and its input port or to
a particular output of the whole diagram. -/
inductive Follow : List E → History P → Nat → Option E → Nat → Prop where
  | boundary (i : Nat) : Follow [] [] i none i
  | enter {p : List E} {l : History P} {a : E} {s : Step P} {i j : Nat} : Enters s i j →
      Follow (a :: p) (s :: l) i (some a) j
  | pass {p : List E} {l : History P} {a : E} {b : Option E} {s : Step P} {i j k : Nat} :
      s.bypass i j → Follow p l j b k → Follow (a :: p) (s :: l) i b k

/-- The wires leaving the output ports of named boxes. -/
inductive Leads : List E → History P → E → Nat → Option E → Nat → Prop where
  | here {p : List E} {l : History P} {a : E} {b : Option E} {s : Step P} {j k : Nat} :
      j < (P.output s.rule).length → Follow p l (s.left.length + j) b k →
      Leads (a :: p) (s :: l) a j b k
  | later {p : List E} {l : History P} {a e : E} {b : Option E} {s : Step P} {i j : Nat} :
      Leads p l a i b j → Leads (e :: p) (s :: l) a i b j

/-- The graph on boxes obtained by forgetting only the port
indices of the actual output-to-input connections. -/
def Feeds (p : List E) (l : History P) (a b : E) := ∃ i j, Leads p l a i (some b) j

/-- Equality of the entire port wiring on named diagrams with
ordered boundary of input length w. The value none denotes the
external output. No vertical coordinates occur in this relation. -/
structure Same (w : Nat) (p : List E) (l : History P) (q : List E) (m : History P) : Prop where
  inputs : ∀ i, i < w → ∀ b j, Follow p l i b j ↔ Follow q m i b j
  outputs : ∀ a i b j, Leads p l a i b j ↔ Leads q m a i b j

/-- A scheduled reading with the specified labels, ordered boundary
and all individual output-to-input connections. -/
def Recorded (x y : Word P) (l : History P) (p : List E) (name : E → P.Box)
    (q : List E) (m : History P) :=
  p.Perm q ∧ Run x m y ∧ m.map Step.rule = q.map name ∧ Same x.length p l q m

end Connections

namespace NamedRegions
variable {J : Type}

/-- Restrict the slot signature along a choice of slot names. -/
def select (A : Signature P.Edge) (u : J → A.Box) : Signature P.Edge :=
  ⟨J,fun i => A.input (u i),fun i => A.output (u i),
    fun i => A.positive (u i),fun i => A.coPositive (u i)⟩

/-- Select the paths filling the chosen slots. -/ def pick (F : Fill A P.sig) (u : J → A.Box) : Fill (select A u) P.sig :=
  ⟨fun i : J => F.insert (u i),fun i : J => F.src (u i),fun i : J => F.dst (u i)⟩
/-- Enumerate the two prescribed slots. -/ def pair (i j : A.Box) (b : Bool) := if b then j else i

end NamedRegions
end WeakUnits.Rewriting

namespace WeakUnits.Rewriting
namespace PortContexts

variable {P : Rules} {A : Signature P.Edge} {E : Type}

/-- Replace a named hole by its prescribed history in the current frame.
An ordinary box contributes exactly one step. -/
def portion (F : Fill A P.sig) (s : Step (slots P A).rules) : History P :=
  match s.rule with
  | .inl i => frame s.left s.right (F.insert i).steps
  | .inr b => [⟨s.left,b,s.right⟩]

/-- Repeat the slot name on every event of its filling. -/ def colours (F : Fill A P.sig) (s : Step (slots P A).rules) :=
  List.replicate (portion F s).length (slot s.rule)

/-- Each step in an expanded hole must have exactly the supplied name.
The reading after expansion is checked against individual port connections. -/
def Witness (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) (s : Path (slots P A).rules) :=
  Linear s.steps ∧ s.src = v.src ∧ ∃ (q : List E) (c : E → Option A.Box),
    Connections.Recorded v.src v.dst v.steps p name q (s.steps.flatMap (portion F)) ∧
    q.map c = s.steps.flatMap (colours F) ∧ ∀ e i, c e = some i ↔ S i e

/-- Existence of a witnessing context and its uniqueness up to exchange. -/
def Unique (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∃ s, Witness v p name F S s ∧ ∀ t, Witness v p name F S t → Exchange t.steps s.steps

/-- The vertices left after each coloured region is contracted to its colour. -/
abbrev Node {B : Type} (c : E → Option B) := B ⊕ {e : E // c e = none}

/-- Send an event to its contracted vertex. -/ def node {B : Type} (c : E → Option B) (e : E) : Node c :=
  match h : c e with
  | some i => .inl i
  | none => .inr ⟨e,h⟩

/-- Contract each marked set and keep every unmarked box on its own. -/
def Arc {B : Type} (p : List E) (l : History P) (c : E → Option B) (i j : Node c) :=
  i ≠ j ∧ ∃ x y, node c x = i ∧ node c y = j ∧ Connections.Feeds p l x y

/-- The regions are disjoint and their contraction has no directed cycle. -/
def Separated (p : List E) (l : History P) (S : A.Box → E → Prop) :=
  (∀ i j e, S i e → S j e → i = j) ∧
    ∃ c : E → Option A.Box, (∀ e i, c e = some i ↔ S i e) ∧
      ∀ i, ¬ Relation.TransGen (Arc p l c) i i

open NamedRegions

/-- Each slot can be realized separately. -/ def Singles (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∀ i : A.Box, let u := fun _ : Unit => i
    ∃ t, Witness v p name (pick F u) (fun j => S (u j)) t

/-- Each pair of distinct slots can be realized together. -/
def Pairs (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∀ i j : A.Box, i ≠ j → let u := pair (A := A) i j
    ∃ t, Witness v p name (pick F u) (fun b => S (u b)) t

end PortContexts
end WeakUnits.Rewriting
namespace WeakUnits.Rewriting
/-- The vertices and endpoints of an edge alphabet. -/ structure Incidence (E : Type) where
  Obj : Type
  src : E → Obj
  dst : E → Obj
namespace Incidence
variable {E : Type}
/-- A composable list of edges with the prescribed endpoints. -/
inductive Walk (G : Incidence E) : G.Obj → List E → G.Obj → Prop where
  | nil (x : G.Obj) : Walk G x [] x
  | cons (a : E) {x y : G.Obj} {u : List E} : G.src a = x → Walk G (G.dst a) u y →
      Walk G x (a::u) y
end Incidence
variable {P : Rules} {A : Signature P.Edge} {E : Type}
/-- Each input and output word is a path with the same endpoints. -/ def Incidence.Legal (G : Incidence E) (A : Signature E) :=
  ∀ b, ∃ x y, G.Walk x (A.input b) y ∧ G.Walk x (A.output b) y
namespace PortContexts
variable {G : Incidence P.Edge} {i j : G.Obj}
/-- The application is typed between the indicated intermediate vertices. -/
def At (G : Incidence P.Edge) (i j : G.Obj) (s : Step P) (a b : G.Obj) :=
  G.Walk i s.left a ∧ G.Walk a (P.input s.rule) b ∧
  G.Walk a (P.output s.rule) b ∧ G.Walk b s.right j

/-- Each step has a unique pair of intermediate vertices. -/ def Typed (G : Incidence P.Edge) (i j : G.Obj) (l : History P) :=
  ∀ s ∈ l, ∃ a b, At G i j s a b ∧ ∀ c d, At G i j s c d → c = a ∧ d = b
open NamedRegions
end PortContexts
namespace Fill
variable {A B : Signature E} (F : Fill A B)
/-- Substitute a path into one box inside its two outside words. -/
def one (a : Step A.rules) : History B.rules := frame a.left a.right (F.insert a.rule).steps

/-- Expand an entire history by concatenating the substitutions. -/
def expand (l : History A.rules) : History B.rules := l.flatMap F.one
end Fill
end WeakUnits.Rewriting
namespace WeakUnits.Rewriting.PortContexts
open NamedRegions
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj} {v : Path P}
    {p : List E} {name : E → P.Box} {F : Fill A P.sig}
    {S : A.Box → E → Prop} {s : Path (slots P A).rules}
/-- Both old boxes and holes may be interpreted by arbitrary parallel
histories over a new signature with the same edge types. -/
def Stable (G : Incidence P.Edge) (i j : G.Obj) (v : Path P)
    (s : Path (slots P A).rules) :=
  ∀ l r : History (slots P A).rules, Exchange s.steps l → Exchange s.steps r →
    ∀ (B : Signature P.Edge), G.Legal B → ∀ H K : Fill (slots P A) B,
      (∀ b, Exchange (H.insert b).steps (K.insert b).steps) →
        Run (P := B.rules) v.src (H.expand l) v.dst ∧ Typed (P := B.rules) G i j (H.expand l) ∧
        Run (P := B.rules) v.src (K.expand r) v.dst ∧ Typed (P := B.rules) G i j (K.expand r) ∧
        Exchange (H.expand l) (K.expand r)
/-- A witnessed context admits exchange-invariant typed substitution with the given endpoints. -/
theorem stable (w : G.Walk i v.src j) (t : Witness v p name F S s) :
    Stable G i j v s := by sorry
/-- A unique simultaneous context with legal slots and stable typing under exchanges and substitutions. -/
def Coherent (G : Incidence P.Edge) (i j : G.Obj) (v : Path P)
    (p : List E) (name : E → P.Box) (F : Fill A P.sig) (S : A.Box → E → Prop) :=
  ∃ s, Witness v p name F S s ∧ G.Legal A ∧
    (∀ t, Witness v p name F S t → Exchange s.steps t.steps) ∧
    (∀ l, Exchange s.steps l → Typed (P := (slots P A).rules) G i j l) ∧ Stable G i j v s
/-- The original family and every injective reindexing give the
same substitution test. No order on the names is required. -/
def Family (G : Incidence P.Edge) (i j : G.Obj) (v : Path P)
    (p : List E) (name : E → P.Box) (F : Fill A P.sig) (S : A.Box → E → Prop) :=
  ∀ (J : Type) (u : J → A.Box), Function.Injective u →
    Coherent G i j v p name (pick F u) (fun j => S (u j))
variable {tag : Fin v.steps.length → P.Box}
    {T : A.Box → Fin v.steps.length → Prop}
/-- The typed simultaneous context exists precisely under the contraction criterion or equivalently the pairwise test. -/
theorem typed_criterion (k : G.Legal P.sig) (w : G.Walk i v.src j)
    (e : v.steps.map Step.rule = (List.finRange v.steps.length).map tag)
    (h : F.Complete) :
    let p := List.finRange v.steps.length
    (Family G i j v p tag F T ↔ Singles v p tag F T ∧ Separated (A := A) p v.steps T) ∧
    (Family G i j v p tag F T ↔ Singles v p tag F T ∧ Pairs v p tag F T) := by sorry
end WeakUnits.Rewriting.PortContexts
