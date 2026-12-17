module
public import Std

@[expose] public section

/-!
# Freeness and faithful embedding of both alphabets

A model consists of two strict monoidal categories on words, with
source, target, identities and a third, internal composition. A
valuation specifies the old generators and a three-arrow for each
full pair of parallel histories. The claim is initiality together
with faithfulness of the evaluation of the old and enlarged word
alphabets. The latter sends old symbols to identities and new letters
to the given three-generators.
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
structure Three (P : Rules) where
  shape : Signature P.Edge
  side : Bool → Fill shape P.sig
  full : ∀ b, (side b).Complete
abbrev Three.enlarged (Z : Three P) := (slots P Z.shape).rules
inductive Axis where
  | horizontal
  | vertical
  deriving DecidableEq
structure Algebra (E : Type) where
  hom : Type
  src : hom → List E
  dst : hom → List E
  id : List E → hom
  seq : hom → hom → hom
  tensor : hom → hom → hom
  src_id : ∀ x, src (id x) = x
  dst_id : ∀ x, dst (id x) = x
  src_seq : ∀ {p q}, dst p = src q → src (seq p q) = src p
  dst_seq : ∀ {p q}, dst p = src q → dst (seq p q) = dst q
  left : ∀ p, seq (id (src p)) p = p
  right : ∀ p, seq p (id (dst p)) = p
  assoc : ∀ {p q r}, dst p = src q → dst q = src r → seq (seq p q) r = seq p (seq q r)
  src_tensor : ∀ p q, src (tensor p q) = src p ++ src q
  dst_tensor : ∀ p q, dst (tensor p q) = dst p ++ dst q
  tensor_id : ∀ x y, tensor (id x) (id y) = id (x ++ y)
  start : ∀ p, tensor (id []) p = p
  stop : ∀ p, tensor p (id []) = p
  horizontal : ∀ p q r, tensor (tensor p q) r = tensor p (tensor q r)
  interchange : ∀ {p q r s}, dst p = src q → dst r = src s →
    tensor (seq p q) (seq r s) = seq (tensor p r) (tensor q s)
namespace Algebra

def fits (A : Algebra E) (d : Axis) (x y : A.hom) := d = .vertical → A.dst x = A.src y

def prod (A : Algebra E) : Axis → A.hom → A.hom → A.hom
  | .horizontal => A.tensor
  | .vertical => A.seq

structure Hom (A B : Algebra E) where
  app : A.hom → B.hom
  src : ∀ a, B.src (app a) = A.src a
  dst : ∀ a, B.dst (app a) = A.dst a
  unit : ∀ x, app (A.id x) = B.id x
  seq : ∀ a b, A.dst a = A.src b → app (A.seq a b) = B.seq (app a) (app b)
  tensor : ∀ a b, app (A.tensor a b) = B.tensor (app a) (app b)
variable (M : Algebra E)

def pad (u v : List E) (a : M.hom) := M.tensor (M.tensor (M.id u) a) (M.id v)
end Algebra

structure Assignment (P : Rules) (A : Algebra P.Edge) where
  gen : P.Box → A.hom
  src : ∀ b, A.src (gen b) = P.input b
  dst : ∀ b, A.dst (gen b) = P.output b
namespace Assignment
variable {D : Algebra P.Edge} (F : Assignment P D)
def step (a : Step P) := D.pad a.left a.right (F.gen a.rule)
def eval : History P → Word P → D.hom
  | [], z => D.id z
  | a::s, z => D.seq (F.step a) (eval s z)
end Assignment
structure Strict3 (E : Type) where
  low : Algebra E
  high : Algebra E
  s : Algebra.Hom high low
  t : Algebra.Hom high low
  e : Algebra.Hom low high
  se : ∀ x, s.app (e.app x) = x
  te : ∀ x, t.app (e.app x) = x
  top : high.hom → high.hom → high.hom
  source : ∀ {a b}, t.app a = s.app b → s.app (top a b) = s.app a
  target : ∀ {a b}, t.app a = s.app b → t.app (top a b) = t.app b
  left : ∀ a, top (e.app (s.app a)) a = a
  right : ∀ a, top a (e.app (t.app a)) = a
  assoc : ∀ {a b c}, t.app a = s.app b → t.app b = s.app c →
    top (top a b) c = top a (top b c)
  interchange : ∀ (d : Axis) {a b c f}, high.fits d a c →
    t.app a = s.app b → t.app c = s.app f →
    high.prod d (top a b) (top c f) = top (high.prod d a c) (high.prod d b f)
variable {Z : Three P} {M N : Strict3 P.Edge}
structure Values (Z : Three P) (M : Strict3 P.Edge) where
  low : Assignment P M.low
  high : Assignment Z.enlarged M.high
  old : ∀ b, high.gen (.inr b) = M.e.app (low.gen b)
  fromGen : ∀ z, M.s.app (high.gen (.inl z)) =
    low.eval ((Z.side false).insert z).steps ((Z.side false).insert z).dst
  toGen : ∀ z, M.t.app (high.gen (.inl z)) =
    low.eval ((Z.side true).insert z).steps ((Z.side true).insert z).dst

structure Prolongs (F : Values Z M) (G : Values Z N)
    (l : Algebra.Hom M.low N.low) (h : Algebra.Hom M.high N.high) : Prop where
  low : ∀ b, l.app (F.low.gen b) = G.low.gen b
  high : ∀ z, h.app (F.high.gen (.inl z)) = G.high.gen (.inl z)
  s : ∀ a, N.s.app (h.app a) = l.app (M.s.app a)
  t : ∀ a, N.t.app (h.app a) = l.app (M.t.app a)
  e : ∀ a, h.app (M.e.app a) = N.e.app (l.app a)
  top : ∀ a b, M.t.app a = M.s.app b → h.app (M.top a b) = N.top (h.app a) (h.app b)

def InitialValues (F : Values Z M) := ∀ (N : Strict3 P.Edge) (G : Values Z N),
  ∃ (l : Algebra.Hom M.low N.low) (h : Algebra.Hom M.high N.high),
    Prolongs F G l h ∧ ∀ l' h', Prolongs F G l' h' →
      (∀ x, l'.app x = l.app x) ∧ ∀ y, h'.app y = h.app y

def FaithfulLetters {A : Algebra P.Edge} (F : Assignment P A) :=
  ∀ p q : Path P, F.eval p.steps p.dst = F.eval q.steps q.dst ↔
    p.src = q.src ∧ Exchange p.steps q.steps

/-- The two free two-dimensional alphabets both embed faithfully.
The second includes one new symbol for each three-generator. -/
theorem free_with_letters (Z : Three P) :
    ∃ (M : Strict3 P.Edge) (F : Values Z M),
      InitialValues F ∧ FaithfulLetters F.low ∧ FaithfulLetters F.high := by sorry
end WeakUnits.Rewriting
