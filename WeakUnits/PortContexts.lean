module
public import WeakUnits.PortOrderSpecification
public import WeakUnits.TwoHoleContexts
public import WeakUnits.PortContraction

@[expose] public section

/-! # Linear contexts expressed in uncoloured histories and ordered ports -/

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

open Color
theorem portion_eq (F : Fill A P.sig) (s : Step (slots P A).rules) :
    portion F s = F.plug.one s := by
  rcases s with ⟨x,i|b,y⟩
  · rfl
  exact (F.old _ _ _).symm

theorem portions (F : Fill A P.sig) (l : History (slots P A).rules) :
    l.flatMap (portion F) = F.plug.expand l := by
  rw [show portion F = F.plug.one from funext (portion_eq F)]
  rfl

theorem coloured (F : Fill A P.sig) (l : History (slots P A).rules) :
    l.flatMap (colours F) = tags (F.mark.expand l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change colours F a ++ l.flatMap (colours F) = tags (F.mark.one a ++ F.mark.expand l)
    rw [ih,colours,portion_eq,← F.tags_one]
    exact List.map_append.symm

end PortContexts
end WeakUnits.Rewriting
