module
public import Std

@[expose] public section

/-!
# Histories of a positive two-computad

A rule acts on a nonempty consecutive word and produces a nonempty word.
A step records both exterior words. A history retains repeated rule
labels and the exact positions where the rules act. All constructions
here are on edge labels. Incidence at the objects can be imposed by
restricting to walks since the two sides of a rule are parallel.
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

@[simp] theorem src_pad (u v : Word P) (a : Step P) :
    (pad u v a).src = u ++ a.src ++ v := by simp [src,pad]
@[simp] theorem dst_pad (u v : Word P) (a : Step P) :
    (pad u v a).dst = u ++ a.dst ++ v := by simp [dst,pad]

theorem pad_pad (p q u v : Word P) (a : Step P) :
    pad p q (pad u v a) = pad (p ++ u) (v ++ q) a := by simp [pad]

@[simp] theorem pad_nil (a : Step P) : pad [] [] a = a := by simp [pad]

theorem pad_inj (u v : Word P) (a b : Step P) (h : pad u v a = pad u v b) : a = b := by
  cases a
  cases b
  simp [pad] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl
end Step

abbrev History (P : Rules) := List (Step P)

def frame (u v : Word P) (l : History P) : History P := l.map (Step.pad u v)

theorem frame_frame (p q u v : Word P) (l : History P) :
    frame p q (frame u v l) = frame (p ++ u) (v ++ q) l := by
  simp [frame, Function.comp_def, Step.pad_pad]

@[simp] theorem frame_nil (l : History P) : frame [] [] l = l := by
  induction l <;> simp_all [frame]

@[simp] theorem frame_append (u v : Word P) (l k : History P) :
    frame u v (l ++ k) = frame u v l ++ frame u v k := List.map_append

inductive Run : Word P → History P → Word P → Prop where
  | nil (x : Word P) : Run x [] x
  | cons {x y : Word P} {a : Step P} {l : History P} :
      x = a.src → Run a.dst l y → Run x (a :: l) y

variable {x y z : Word P} {l k m : History P}

namespace Run

theorem single (a : Step P) : Run a.src [a] a.dst := .cons rfl (.nil _)

theorem cons_iff {a : Step P} :
    Run x (a::l) y ↔ x = a.src ∧ Run a.dst l y :=
  ⟨fun h => by cases h; exact ⟨by assumption,by assumption⟩,fun ⟨p,h⟩ => .cons p h⟩

@[simp] theorem empty : Run x [] y ↔ x = y :=
  ⟨fun h => by cases h; rfl, fun e => e ▸ .nil _⟩

theorem append (a : Run x l y) (b : Run y k z) : Run x (l ++ k) z := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e (ih b)

theorem split (h : Run x (l ++ k) z) : ∃ y, Run x l y ∧ Run y k z := by
  induction l generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons a l ih =>
    obtain ⟨e,r⟩ := cons_iff.mp h
    obtain ⟨y,b,c⟩ := ih r
    exact ⟨y,.cons e b,c⟩

theorem dst_eq (a : Run x l y) (b : Run x l z) : y = z := by
  induction a with
  | nil => exact empty.mp b
  | cons _ _ ih => exact ih (cons_iff.mp b).2

theorem src_eq (a : Run x l z) (b : Run y l z) : x = y := by
  cases a with
  | nil => exact (empty.mp b).symm
  | cons e _ => exact e.trans (cons_iff.mp b).1.symm

theorem whisker (h : Run x l y) (u v : Word P) :
    Run (u ++ x ++ v) (frame u v l) (u ++ y ++ v) := by
  induction h with
  | nil => exact .nil _
  | @cons x y a l e _ ih =>
    apply Run.cons
    · rw [e,Step.src_pad]
    rw [Step.dst_pad]
    exact ih

end Run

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

namespace Exchange

theorem length (h : Exchange l k) : l.length = k.length := by
  induction h with
  | refl => rfl
  | swap => simp
  | symm _ ih => exact ih.symm
  | trans _ _ ih h => exact ih.trans h

theorem prepend (p : History P) (h : Exchange l k) : Exchange (p ++ l) (p ++ k) := by
  induction h with
  | refl => exact .refl _
  | swap s t u v w a b => simpa using swap (p ++ s) t u v w a b
  | symm _ ih => exact ih.symm
  | trans _ _ ih h => exact ih.trans h

theorem suffix (h : Exchange l k) (q : History P) : Exchange (l ++ q) (k ++ q) := by
  induction h with
  | refl => exact .refl _
  | swap s t u v w a b => simpa using swap s (t ++ q) u v w a b
  | symm _ ih => exact ih.symm
  | trans _ _ ih h => exact ih.trans h

theorem append {l' k' : History P} (h : Exchange l k) (g : Exchange l' k') :
    Exchange (l ++ l') (k ++ k') := (h.suffix _).trans (g.prepend _)

theorem whisker (h : Exchange l k) (x y : Word P) : Exchange (frame x y l) (frame x y k) := by
  induction h with
  | refl => exact .refl _
  | swap s t u v w a b =>
    simpa [frame,Step.pad,NW,NE,SW,SE] using
      swap (frame x y s) (frame x y t) (x ++ u) v (w ++ y) a b
  | symm _ ih => exact ih.symm
  | trans _ _ ih h => exact ih.trans h

theorem preserves (h : Exchange l k) : Run x l y ↔ Run x k y := by
  induction h with
  | refl => rfl
  | swap s t u v w a b =>
    have cut (p q : History P) : Run x (p ++ q) y ↔ ∃ z, Run x p z ∧ Run z q y :=
      ⟨Run.split,fun ⟨_,a,b⟩ => a.append b⟩
    simp only [cut s,Run.cons_iff,Step.src,Step.dst,NW,NE,SE,SW,List.append_assoc]
  | symm _ ih => exact ih.symm
  | trans _ _ ih h => exact ih.trans h

end Exchange
end WeakUnits.Rewriting
