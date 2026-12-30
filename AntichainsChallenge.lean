module
public import Std
@[expose] public section
/-! # Discrete histories as two-arrows on the enlarged alphabet
Read each marked box as one three-step and keep the old boxes fixed.
An empty history is distinguished by its starting two-arrow. -/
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
namespace Path
def agree (p q : Path P) : Prop := p.src = q.src ∧ Exchange p.steps q.steps
def setoid (P : Rules) : Setoid (Path P) where
  r := agree
  iseqv := ⟨fun _ => ⟨rfl,.refl _⟩,fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h e => ⟨h.1.trans e.1,h.2.trans e.2⟩⟩
end Path

def Cell (P : Rules) := Quotient (Path.setoid P)
namespace Cell

def ofPath (p : Path P) : Cell P := Quotient.mk _ p
end Cell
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
/-- An ordinary two-arrow in which each distinguished symbol occurs
exactly once. Unselected letters may repeat arbitrarily. -/
structure Context (P : Rules) (A : Signature P.Edge) where
  cell : Cell (slots P A).rules
  valid : ∃ p, cell = Cell.ofPath p ∧ Linear p.steps
namespace Context

def ofPath (p : Path (slots P A).rules) (h : Linear p.steps) : Context P A :=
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
abbrev arity : Signature P.Edge where
  Box := I
  input i := Z.shape.input (z i)
  output i := Z.shape.output (z i)
  positive i := Z.shape.positive (z i)
  coPositive i := Z.shape.coPositive (z i)
end Three

structure Cube (Z : Three P) (I : Type) where
  rule : I → Z.shape.Box
  ctx : Context P (Z.arity rule)
abbrev Action (Z : Three P) := Cube Z Unit
abbrev Square (Z : Three P) := Cube Z Bool
def duo {α : Type} (a b : α) : Bool → α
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

noncomputable def project (C : Cube Z I) (s : I → Bool) (i : I)
    (l : History (slots P (Z.arity C.rule)).rules) :=
  l.flatMap fun a => (insert C s i a.rule).map (Step.pad a.left a.right)

def Edge (C : Cube Z I) (s : I → Bool) (i : I) (a : Action Z) : Prop :=
  ∃ p : Path (slots P (Z.arity C.rule)).rules, C.ctx.cell = Cell.ofPath p ∧
    ∃ (q : Path (slots P (Z.arity (fun _ : Unit => C.rule i))).rules) (ok : Linear q.steps),
      a = ⟨fun _ => C.rule i,Context.ofPath q ok⟩ ∧ q.src = p.src ∧ q.steps = project C s i p.steps

def ExchangePair (a b c d : Action Z) : Prop :=
  ∃ S : Square Z, Edge S (duo false false) false a ∧ Edge S (duo true false) true b ∧
    Edge S (duo false false) true c ∧ Edge S (duo false true) false d
end WeakUnits.Rewriting.Syntax
namespace WeakUnits.Rewriting
inductive Axis where
  | horizontal
  | vertical
  deriving DecidableEq
structure Slot where
  axis : Axis
  second : Bool

def Axis.L (d : Axis) : Slot := ⟨d,false⟩
def Axis.R (d : Axis) : Slot := ⟨d,true⟩
namespace Marked
variable {P : Rules} {Z : Three P} {E : Type}
abbrev Script (Z : Three P) (E : Type) := List (E × Action Z)

def labels (l : Script Z E) : List E := l.map Prod.fst
def plain (l : Script Z E) : List (Action Z) := l.map Prod.snd
end Marked
variable {I J : Type}
def Enumerates (p : List I) := p.Nodup ∧ ∀ i, i ∈ p
namespace Three
variable {P : Rules}
abbrev enlarged (Z : Three P) := (slots P Z.shape).rules
end Three
end WeakUnits.Rewriting
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

/-- Read the printed context, replacing the open hole by the chosen
side of its three-generator. Ordinary boxes stay unchanged. -/
def BoundaryAt (a : Action Z) (i : Bool) (x : Cell P) : Prop :=
  ∃ (p : Path (slots P (Z.arity a.rule)).rules) (q : Path P),
    a.ctx.cell = Cell.ofPath p ∧ x = Cell.ofPath q ∧ q.src = p.src ∧
    q.steps = p.steps.flatMap fun t => frame (P := P) t.left t.right
      (match t.rule with
       | .inl j => ((Z.side i).insert (a.rule j)).steps
       | .inr b => [⟨[],b,[]⟩])

inductive Executes : Cell P → Script Z I → Cell P → Prop
  | nil (x : Cell P) : Executes x [] x
  | cons {x y z : Cell P} {l : Script Z I} {i : I} {a : Action Z} : BoundaryAt a false x → BoundaryAt a true y →
      Executes y l z → Executes x ((i,a)::l) z
def Composes (d : Axis) (x y z : Cell P) : Prop :=
  ∃ p q r, x = Cell.ofPath p ∧ y = Cell.ofPath q ∧ z = Cell.ofPath r ∧
    match d with
    | .horizontal => r.src = p.src ++ q.src ∧
        r.steps = frame [] q.src p.steps ++ frame p.dst [] q.steps
    | .vertical => p.dst = q.src ∧ r.src = p.src ∧ r.steps = p.steps ++ q.steps

/-- Add the idle cell to the context. Its boxes use the right summand
so that only the original hole remains open. -/
def Mounted (w : Slot) (y : Cell P) (a b : Action Z) : Prop :=
  ∃ (q : Path P) (u : Path (slots P (Z.arity a.rule)).rules)
      (t : Context P (Z.arity a.rule)),
    y = Cell.ofPath q ∧ u.src = q.src ∧
    u.steps = q.steps.map (fun s => ⟨s.left,.inr s.rule,s.right⟩) ∧ b = ⟨a.rule,t⟩ ∧
    if w.second then Composes w.axis (Cell.ofPath u) a.ctx.cell t.cell
    else Composes w.axis a.ctx.cell (Cell.ofPath u) t.cell
/-- First run the left input next to the initial right cell.
Then run the right input next to the final left cell. -/
def Packed (d : Axis) (y x' : Cell P) (p : Script Z I) (q : Script Z J)
    (s : Script Z (I ⊕ J)) : Prop :=
  ∃ f g : Action Z → Action Z,
    (∀ a ∈ plain p, Mounted d.L y a (f a)) ∧ (∀ a ∈ plain q, Mounted d.R x' a (g a)) ∧
    s = p.map (Prod.map Sum.inl f) ++ q.map (Prod.map Sum.inr g)

inductive Turn : Script Z I → Script Z I → Prop
  | first {a b c d : Action Z} (i j : I) (s : Script Z I) : ExchangePair a b c d →
      Turn ((i,a)::(j,b)::s) ((j,c)::(i,d)::s)
  | later (z : I × Action Z) {s t : Script Z I} : Turn s t → Turn (z::s) (z::t)

inductive Turns : Script Z I → Script Z I → Prop
  | done (s) : Turns s s
  | next {s t u : Script Z I} : Turn s t → Turns t u → Turns s u

def Earlier [DecidableEq I] (s : Script Z I) (i j : I) :=
  ∀ t, Turns s t → (labels t).idxOf i < (labels t).idxOf j

/-- Forget all names, keeping only the actions and their order. -/
def unnamed (p : Script Z I) : Script Z Unit := p.map fun t => ((),t.2)

/-- Marked holes become the extra boxes, ordinary boxes keep their names. -/
def Draws (C : Cube Z I) (z : Cell Z.enlarged) : Prop :=
  ∃ (p : Path (slots P (Z.arity C.rule)).rules) (q : Path Z.enlarged),
    C.ctx.cell = Cell.ofPath p ∧ z = Cell.ofPath q ∧ q.src = p.src ∧
    q.steps = p.steps.map (fun a => ⟨a.left,Sum.map C.rule id a.rule,a.right⟩)

def Starts (C : Cube Z I) (x : Cell P) : Prop :=
  ∃ (p : Path (slots P (Z.arity C.rule)).rules) (q : Path P),
    C.ctx.cell = Cell.ofPath p ∧ x = Cell.ofPath q ∧ q.src = p.src ∧
    q.steps = p.steps.flatMap fun a => frame (P := P) a.left a.right
      (match a.rule with
       | .inl j => ((Z.side false).insert (C.rule j)).steps
       | .inr b => [⟨[],b,[]⟩])

def Follows [DecidableEq I] (C : Cube Z I) : (I → Bool) → Script Z I → Prop
  | _, [] => True
  | s, (i,a)::l => Edge C s i a ∧ Follows C (fun j => if j = i then true else s j) l

def Reads [DecidableEq I] (z : Cell Z.enlarged) (x : Cell P) (p : Script Z I) : Prop :=
  Enumerates (labels p) ∧ ∃ C : Cube Z I,
    Draws C z ∧ Starts C x ∧ Follows C (fun _ => false) p

theorem expands (z : Cell Z.enlarged) :
    ∃ (n : Nat) (x : Cell P) (p : Script Z (Fin n)), Reads z x p := by sorry
section
variable [DecidableEq I] {z : Cell Z.enlarged}
theorem Reads.valid (t : Reads z x p) :
    (∃ y, Executes x p y) ∧ ∀ i j, ¬ Earlier p i j := by sorry
end
theorem same_diagram [DecidableEq I] [DecidableEq J] {z w : Cell Z.enlarged}
    (l : Reads z x p) (k : Reads w y q) :
    z = w ↔ x = y ∧ Turns (unnamed p) (unnamed q) := by sorry
theorem antichain [DecidableEq I] (r : Executes x p x') (m : Enumerates (labels p)) :
    (∀ i j, ¬ Earlier p i j) ↔
    ∃ z, Reads z x p ∧ ∀ w, Reads w x p → w = z := by sorry
variable {z t u : Cell Z.enlarged}
theorem expanded_product [DecidableEq I] [DecidableEq J] (l : Reads z x p) (k : Reads t y q)
    (e : Composes d z t u) (r : Executes x p x') :
    ∃ v s, Composes d x y v ∧ Packed d y x' p q s ∧ Reads u v s := by sorry
end WeakUnits.Rewriting.Syntax
