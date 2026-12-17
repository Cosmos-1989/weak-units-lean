module
public import WeakUnits.Orbit

@[expose] public section

/-! # Composable paths of three-generators modulo unmarked square swaps -/
namespace WeakUnits.Rewriting

variable {P : Rules} {Z : Three P}
abbrev Steps3 (Z : Three P) := List (Action Z)

inductive Run3 : Cell P → Steps3 Z → Cell P → Prop
  | nil (x) : Run3 x [] x
  | cons {x y a l} : x = a.atSide false → Run3 (a.atSide true) l y → Run3 x (a::l) y

variable {x y z : Cell P} {l k m : Steps3 Z} {a b : Action Z}

namespace Run3

@[simp] theorem empty : Run3 (Z := Z) x [] y ↔ x = y :=
  ⟨fun h => by cases h; rfl,fun h => h ▸ .nil _⟩

theorem cons_iff : Run3 x (a::l) y ↔ x = a.atSide false ∧ Run3 (a.atSide true) l y :=
  ⟨fun h => by cases h; exact ⟨by assumption,by assumption⟩,fun h => .cons h.1 h.2⟩

theorem append (f : Run3 x l y) (g : Run3 y k z) : Run3 x (l ++ k) z := by
  induction f with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem split (h : Run3 x (l ++ k) z) : ∃ y, Run3 x l y ∧ Run3 y k z := by
  induction l generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons a l ih =>
    obtain ⟨e,h⟩ := cons_iff.mp h
    obtain ⟨y,f,g⟩ := ih h
    exact ⟨y,.cons e f,g⟩

theorem dst_eq (h : Run3 x l y) (g : Run3 x l z) : y = z := by
  induction h with
  | nil => exact empty.mp g
  | cons _ _ ih => exact ih (cons_iff.mp g).2

theorem src_eq (h : Run3 x l z) (g : Run3 y l z) : x = y := by
  cases h with
  | nil => exact (empty.mp g).symm
  | cons e _ => exact e.trans (cons_iff.mp g).1.symm
end Run3

inductive Shift : Steps3 Z → Steps3 Z → Prop
  | first {a b c d} (l : Steps3 Z) : Swap a b c d → Shift (a::b::l) (c::d::l)
  | later (a : Action Z) {l k} : Shift l k → Shift (a::l) (a::k)

namespace Shift

theorem reverse (h : Shift l k) : Shift k l := by
  induction h with
  | first _ p => exact .first _ p.reverse
  | later _ _ ih => exact .later _ ih

theorem preserves (h : Shift l k) (g : Run3 x l y) : Run3 x k y := by
  induction h generalizing x with
  | @first a b c d l p =>
    obtain ⟨t,m⟩ := Run3.cons_iff.mp g
    obtain ⟨_,s⟩ := Run3.cons_iff.mp m
    exact .cons (t.trans p.start.meet) (.cons p.reverse.middle.meet (p.finish.meet.symm ▸ s))
  | later _ _ ih =>
    obtain ⟨t,g⟩ := Run3.cons_iff.mp g
    exact .cons t (ih g)

theorem length (h : Shift l k) : l.length = k.length := by
  induction h with
  | first => rfl
  | later _ _ ih => exact congrArg Nat.succ ih

theorem suffix (h : Shift l k) (u : Steps3 Z) : Shift (l ++ u) (k ++ u) := by
  induction h with
  | first _ p => exact .first _ p
  | later _ _ ih => exact .later _ ih

theorem after (p : Steps3 Z) (h : Shift l k) : Shift (p ++ l) (p ++ k) := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact .later _ ih

end Shift

inductive Exchange3 : Steps3 Z → Steps3 Z → Prop
  | refl (l : Steps3 Z) : Exchange3 l l
  | step {l k m : Steps3 Z} : Shift l k → Exchange3 k m → Exchange3 l m

namespace Exchange3

theorem one (h : Shift l k) : Exchange3 l k := .step h (.refl _)

theorem trans (h : Exchange3 l k) (g : Exchange3 k m) : Exchange3 l m := by
  induction h with
  | refl => exact g
  | step t _ ih => exact .step t (ih g)

theorem symm (h : Exchange3 l k) : Exchange3 k l := by
  induction h with
  | refl => exact .refl _
  | step t _ ih => exact ih.trans (one t.reverse)

theorem preserves (h : Exchange3 l k) (g : Run3 x l y) : Run3 x k y := by
  induction h with
  | refl => exact g
  | step t _ ih => exact ih (t.preserves g)

theorem length (h : Exchange3 l k) : l.length = k.length := by
  induction h with
  | refl => rfl
  | step t _ ih => exact t.length.trans ih

theorem suffix (h : Exchange3 l k) (u : Steps3 Z) : Exchange3 (l ++ u) (k ++ u) := by
  induction h with
  | refl => exact .refl _
  | step t _ ih => exact .step (t.suffix _) ih

theorem after (p : Steps3 Z) (h : Exchange3 l k) : Exchange3 (p ++ l) (p ++ k) := by
  induction h with
  | refl => exact .refl _
  | step t _ ih => exact .step (t.after _) ih

theorem append {l' k'} (h : Exchange3 l k) (g : Exchange3 l' k') :
    Exchange3 (l ++ l') (k ++ k') := (h.suffix _).trans (g.after _)

end Exchange3

structure Path3 (Z : Three P) where
  src : Cell P
  dst : Cell P
  steps : Steps3 Z
  runs : Run3 src steps dst

namespace Path3

def agree (p q : Path3 Z) := p.src = q.src ∧ Exchange3 p.steps q.steps

theorem end_eq {p q : Path3 Z} (h : p.agree q) : p.dst = q.dst := by
  have g := h.2.preserves p.runs
  rw [h.1] at g
  exact g.dst_eq q.runs

def setoid (Z : Three P) : Setoid (Path3 Z) where
  r := agree
  iseqv := ⟨fun _ => ⟨rfl,.refl _⟩,fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h e => ⟨h.1.trans e.1,h.2.trans e.2⟩⟩

def id (x : Cell P) : Path3 Z := ⟨x,x,[],.nil _⟩
noncomputable def single (a : Action Z) : Path3 Z := ⟨_,_,[a],.cons rfl (.nil _)⟩

def seq (p q : Path3 Z) (h : p.dst = q.src) : Path3 Z :=
  ⟨p.src,q.dst,p.steps ++ q.steps,p.runs.append (h.symm ▸ q.runs)⟩

end Path3

def Cell3 (Z : Three P) := Quotient (Path3.setoid Z)

namespace Cell3
def ofPath (p : Path3 Z) : Cell3 Z := Quotient.mk _ p
theorem eq {p q : Path3 Z} : ofPath p = ofPath q ↔ p.agree q :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := Path3.setoid Z) h⟩

def src : Cell3 Z → Cell P := Quotient.lift Path3.src (fun _ _ h => h.1)
def dst : Cell3 Z → Cell P := Quotient.lift Path3.dst (fun _ _ h => Path3.end_eq h)
def count : Cell3 Z → Nat := Quotient.lift (fun p => p.steps.length) (fun _ _ h => h.2.length)

theorem rep (a : Cell3 Z) : ∃ p, a = ofPath p := Quotient.inductionOn a fun p => ⟨p,rfl⟩

def id (x : Cell P) : Cell3 Z := ofPath (Path3.id x)
noncomputable def single (a : Action Z) := ofPath (Path3.single a)

theorem zero_iff (a : Cell3 Z) : a.count = 0 ↔ a = id a.src := by
  constructor
  · obtain ⟨⟨x,y,l,h⟩,rfl⟩ := a.rep
    intro e
    obtain rfl := List.length_eq_zero_iff.mp (show l.length = 0 from e)
    obtain rfl := Run3.empty.mp h
    rfl
  · intro e
    rw [e]
    rfl

end Cell3
end WeakUnits.Rewriting
