module
public import Std

@[expose] public section

/-!
# One-hole, two-hole and simultaneous substitution

Every port is numbered from the left. A support singles out the original
boxes of the occurrence, including when several occurrences use the same
word of generators. The comparison is modulo exchange of disjoint steps.
For a directed graph the final two statements keep the object endpoints
of all the steps, both before and after substitution.
-/
namespace WeakUnits.Rewriting
structure Rules where
  Edge : Type
  Box : Type
  input : Box → List Edge
  output : Box → List Edge
  positive : ∀ a, input a ≠ []
  coPositive : ∀ a, output a ≠ []
variable {P : Rules}
abbrev Word (P : Rules) := List P.Edge
structure Step (P : Rules) where
  left : Word P
  rule : P.Box
  right : Word P
namespace Step
def src (a : Step P) : Word P := a.left ++ P.input a.rule ++ a.right
def dst (a : Step P) : Word P := a.left ++ P.output a.rule ++ a.right
def pad (u v : Word P) (a : Step P) : Step P := ⟨u ++ a.left,a.rule,a.right ++ v⟩
end Step
abbrev History (P : Rules) := List (Step P)
def frame (u v : Word P) (l : History P) : History P := l.map (Step.pad u v)
inductive Run : Word P → History P → Word P → Prop where
  | nil (x : Word P) : Run x [] x
  | cons {x y : Word P} {a : Step P} {l : History P} :
      x = a.src → Run a.dst l y → Run x (a :: l) y
/-- The two sequentializations of a pair of separated boxes.
The gap may be empty. We distinguish the left box from the right
box here. Reversibility is provided by Exchange.symm. -/
def NW (u v w : Word P) (a b : P.Box) : Step P := ⟨u,a,v ++ P.input b ++ w⟩
def SE (u v w : Word P) (a b : P.Box) : Step P := ⟨u ++ P.output a ++ v,b,w⟩
def NE (u v w : Word P) (a b : P.Box) : Step P := ⟨u ++ P.input a ++ v,b,w⟩
def SW (u v w : Word P) (a b : P.Box) : Step P := ⟨u,a,v ++ P.output b ++ w⟩
/-- Exchange equivalence on words. We restrict this relation to actual
runs in each hom set. -/
inductive Exchange : History P → History P → Prop where
  | refl (l : History P) : Exchange l l
  | swap (p q : History P) (u v w : Word P) (a b : P.Box) :
      Exchange (p ++ NW u v w a b :: SE u v w a b :: q)
        (p ++ NE u v w a b :: SW u v w a b :: q)
  | symm {l k : History P} : Exchange l k → Exchange k l
  | trans {l k m : History P} : Exchange l k → Exchange k m → Exchange l m
structure Path (P : Rules) where
  src : Word P
  dst : Word P
  steps : History P
  runs : Run src steps dst
def Step.bypass (s : Step P) (i j : Nat) : Prop :=
  (i < s.left.length ∧ j = i) ∨
  ∃ k, i = s.left.length + (P.input s.rule).length + k ∧
       j = s.left.length + (P.output s.rule).length + k

inductive Unused : History P → Nat → Nat → Prop where
  | nil (n : Nat) : Unused ([] : History P) n n
  | cons {l : History P} {s : Step P} {i j k : Nat} :
      s.bypass i j → Unused l j k → Unused (s::l) i k

def Full (x : Word P) (l : History P) : Prop :=
  l ≠ [] ∧ ∀ i, i < x.length → ∀ j, ¬ Unused l i j
structure Signature (E : Type) where
  Box : Type
  input : Box → List E
  output : Box → List E
  positive : ∀ a, input a ≠ []
  coPositive : ∀ a, output a ≠ []
variable {E : Type}
abbrev Signature.rules (A : Signature E) : Rules :=
  ⟨E,A.Box,A.input,A.output,A.positive,A.coPositive⟩
abbrev Rules.sig (P : Rules) : Signature P.Edge :=
  ⟨P.Box,P.input,P.output,P.positive,P.coPositive⟩
structure Fill (A B : Signature E) where
  insert : A.Box → Path B.rules
  src : ∀ a, (insert a).src = A.input a
  dst : ∀ a, (insert a).dst = A.output a
variable {A : Signature P.Edge}
abbrev Signature.sum (A B : Signature E) : Signature E where
  Box := A.Box ⊕ B.Box
  input := Sum.elim A.input B.input
  output := Sum.elim A.output B.output
  positive := by rintro (a|b); exact A.positive _; exact B.positive _
  coPositive := by rintro (a|b); exact A.coPositive _; exact B.coPositive _
abbrev slots (P : Rules) (A : Signature P.Edge) := A.sum P.sig
def Fill.Complete (F : Fill A P.sig) : Prop := ∀ i, Full (A.input i) (F.insert i).steps

def slot {J K : Type} : J ⊕ K → Option J := Sum.elim some (fun _ => none)

def holes (l : History (slots P A).rules) : List A.Box := l.filterMap (fun s => slot s.rule)

def Linear (l : History (slots P A).rules) : Prop :=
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

def select (A : Signature P.Edge) (u : J → A.Box) : Signature P.Edge :=
  ⟨J,fun i => A.input (u i),fun i => A.output (u i),
    fun i => A.positive (u i),fun i => A.coPositive (u i)⟩

def pick (F : Fill A P.sig) (u : J → A.Box) : Fill (select A u) P.sig :=
  ⟨fun i : J => F.insert (u i),fun i : J => F.src (u i),fun i : J => F.dst (u i)⟩
def pair (i j : A.Box) (b : Bool) := if b then j else i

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

def colours (F : Fill A P.sig) (s : Step (slots P A).rules) :=
  List.replicate (portion F s).length (slot s.rule)

/-- Each step in an expanded hole must have exactly the supplied name.
The reading after expansion is checked against individual port connections. -/
def Witness (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) (s : Path (slots P A).rules) :=
  Linear s.steps ∧ s.src = v.src ∧ ∃ (q : List E) (c : E → Option A.Box),
    Connections.Recorded v.src v.dst v.steps p name q (s.steps.flatMap (portion F)) ∧
    q.map c = s.steps.flatMap (colours F) ∧ ∀ e i, c e = some i ↔ S i e

def Unique (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∃ s, Witness v p name F S s ∧ ∀ t, Witness v p name F S t → Exchange t.steps s.steps

abbrev Node {B : Type} (c : E → Option B) := B ⊕ {e : E // c e = none}

def node {B : Type} (c : E → Option B) (e : E) : Node c :=
  match h : c e with
  | some i => .inl i
  | none => .inr ⟨e,h⟩

/-- Contract each marked set and keep every unmarked box on its own. -/
def Arc {B : Type} (p : List E) (l : History P) (c : E → Option B) (i j : Node c) :=
  i ≠ j ∧ ∃ x y, node c x = i ∧ node c y = j ∧ Connections.Feeds p l x y

def Separated (p : List E) (l : History P) (S : A.Box → E → Prop) :=
  (∀ i j e, S i e → S j e → i = j) ∧
    ∃ c : E → Option A.Box, (∀ e i, c e = some i ↔ S i e) ∧
      ∀ i, ¬ Relation.TransGen (Arc p l c) i i

open NamedRegions

def Singles (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∀ i : A.Box, let u := fun _ : Unit => i
    ∃ t, Witness v p name (pick F u) (fun j => S (u j)) t

def Pairs (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∀ i j : A.Box, i ≠ j → let u := pair (A := A) i j
    ∃ t, Witness v p name (pick F u) (fun b => S (u b)) t

/-- Lemmas 2.2 and 2.3. Once the letters of a history are numbered,
test arbitrary prescribed supports by one-hole and two-hole substitutions.
No coordinates or auxiliary cells occur in this criterion. -/
theorem contexts (v : Path P) :
    let p := List.finRange v.steps.length
    ∃ name : Fin v.steps.length → P.Box, v.steps.map Step.rule = p.map name ∧
      ∀ {A : Signature P.Edge} (F : Fill A P.sig), F.Complete →
        ∀ S : A.Box → Fin v.steps.length → Prop,
        ((∃ t, Witness v p name F S t) ↔ Unique v p name F S) ∧
        (Unique v p name F S ↔ Singles v p name F S ∧ Separated (A := A) p v.steps S) ∧
        (Unique v p name F S ↔ Singles v p name F S ∧ Pairs v p name F S) ∧
        (Unique v p name F S → ∀ (J : Type) (u : J → A.Box), Function.Injective u →
          Unique v p name (pick F u) (fun j => S (u j))) := by sorry

end PortContexts
end WeakUnits.Rewriting

namespace WeakUnits.Orders
universe u
variable {E : Type u}
def Extends (R : E → E → Prop) (w : List E) : Prop :=
  w.Pairwise (fun a b => ¬ R b a)
end WeakUnits.Orders
namespace WeakUnits.Rewriting
structure Incidence (E : Type) where
  Obj : Type
  src : E → Obj
  dst : E → Obj
namespace Incidence
variable {E : Type}
inductive Walk (G : Incidence E) : G.Obj → List E → G.Obj → Prop where
  | nil (x : G.Obj) : Walk G x [] x
  | cons (a : E) {x y : G.Obj} {u : List E} : G.src a = x → Walk G (G.dst a) u y →
      Walk G x (a::u) y
end Incidence
variable {P : Rules} {A : Signature P.Edge} {E : Type}
def Incidence.Legal (G : Incidence E) (A : Signature E) :=
  ∀ b, ∃ x y, G.Walk x (A.input b) y ∧ G.Walk x (A.output b) y
namespace PortContexts
variable {G : Incidence P.Edge} {i j : G.Obj}
def At (G : Incidence P.Edge) (i j : G.Obj) (s : Step P) (a b : G.Obj) :=
  G.Walk i s.left a ∧ G.Walk a (P.input s.rule) b ∧
  G.Walk a (P.output s.rule) b ∧ G.Walk b s.right j

def Typed (G : Incidence P.Edge) (i j : G.Obj) (l : History P) :=
  ∀ s ∈ l, ∃ a b, At G i j s a b ∧ ∀ c d, At G i j s c d → c = a ∧ d = b
open Connections
/-- For any numbering by position, one endpoint assignment works
throughout all linear extensions, including repeated occurrences. -/
theorem typed_history (v : Path P) (k : G.Legal P.sig) (w : G.Walk i v.src j) :
    let l := v.steps
    let p := List.finRange l.length
    let R := Relation.TransGen (Feeds p l)
    G.Walk i v.dst j ∧ ∀ name : Fin l.length → P.Box, l.map Step.rule = p.map name →
      ∃ a b : P.Box → G.Obj,
        (∀ r, G.Walk (a r) (P.input r) (b r) ∧ G.Walk (a r) (P.output r) (b r)) ∧
        (∀ q m, Recorded v.src v.dst l p name q m → Typed G i j m ∧
          ∀ e s, (e,s) ∈ q.zip m → At G i j s (a (name e)) (b (name e))) ∧
        (∀ q, p.Perm q ∧ Orders.Extends R q ↔
          ∃ m, Recorded v.src v.dst l p name q m ∧
            ∀ t, Recorded v.src v.dst l p name q t → t = m) ∧
        ∀ m, Exchange l m ↔ ∃ q, Recorded v.src v.dst l p name q m ∧
          ∀ r, Recorded v.src v.dst l p name r m → r = q := by sorry
variable {v : Path P} {p : List E} {name : E → P.Box} {F : Fill A P.sig}
    {S : A.Box → E → Prop} {s : Path (slots P A).rules}
/-- Every representation of the context is a composable history
with the original endpoints. Every other filling has the same external
boundary. No object labels for the holes are assumed. -/
theorem legal_context (k : G.Legal P.sig) (w : G.Walk i v.src j)
    (t : Witness v p name F S s) :
    s.src = v.src ∧ s.dst = v.dst ∧ G.Walk i s.src j ∧ G.Walk i s.dst j ∧ G.Legal A ∧
    (∀ b : A.Box, ∃ x y, G.Walk x (A.input b) y ∧ G.Walk x (A.output b) y ∧
      ∀ c d, G.Walk c (A.input b) d ∨ G.Walk c (A.output b) d → c = x ∧ d = y) ∧
    ∀ l, Exchange s.steps l →
      Typed (P := (slots P A).rules) G i j l ∧
      ∀ H : Fill A P.sig,
        Run v.src (l.flatMap (portion H)) v.dst ∧ Typed G i j (l.flatMap (portion H)) := by sorry
end PortContexts
end WeakUnits.Rewriting
