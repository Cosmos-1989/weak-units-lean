module
public import WeakUnits.WordFree

@[expose] public section

/-!
# Substitution, before and after taking exchange classes

All signatures in a substitution have the same edge alphabet. Replacing
a generator by a path expands one step to the entire framed path. Composition
is strict on raw paths, so positions in a nested expansion can be followed
before appealing to any exchange.
-/
namespace WeakUnits.Rewriting

structure Signature (E : Type) where
  Box : Type
  input : Box → List E
  output : Box → List E
  positive : ∀ a, input a ≠ []
  coPositive : ∀ a, output a ≠ []

variable {E : Type} {A B C D : Signature E}

abbrev Signature.rules (A : Signature E) : Rules :=
  ⟨E,A.Box,A.input,A.output,A.positive,A.coPositive⟩

abbrev Rules.sig (P : Rules) : Signature P.Edge :=
  ⟨P.Box,P.input,P.output,P.positive,P.coPositive⟩

@[simp] theorem Path.src_box (P : Rules) (b : P.Box) : (box P b).src = P.input b := by
  simp [box,ofStep,Step.src]

@[simp] theorem Path.dst_box (P : Rules) (b : P.Box) : (box P b).dst = P.output b := by
  simp [box,ofStep,Step.dst]

structure Fill (A B : Signature E) where
  insert : A.Box → Path B.rules
  src : ∀ a, (insert a).src = A.input a
  dst : ∀ a, (insert a).dst = A.output a

theorem Path.ext {P : Rules} {p q : Path P} (a : p.src = q.src) (b : p.dst = q.dst)
    (c : p.steps = q.steps) : p = q := by
  cases p; cases q; cases a; cases b; cases c; rfl

namespace Fill
variable (F : Fill A B) {x y : Word A.rules} {l k : History A.rules}

def one (a : Step A.rules) : History B.rules := frame a.left a.right (F.insert a.rule).steps

def expand (l : History A.rules) : History B.rules := l.flatMap F.one

@[simp] theorem empty : F.expand [] = [] := rfl

@[simp] theorem cons (s : Step A.rules) (l : History A.rules) :
    F.expand (s::l) = F.one s ++ F.expand l := rfl

@[simp] theorem append (l k : History A.rules) :
    F.expand (l ++ k) = F.expand l ++ F.expand k := List.flatMap_append

@[simp] theorem framed (u v : List E) (l : History A.rules) :
    F.expand (frame u v l) = frame u v (F.expand l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change F.expand (Step.pad u v a :: frame u v l) = _
    rw [cons,cons,frame_append,ih,one,one,frame_frame]
    rfl

theorem placed (s : Step A.rules) : Run (P := B.rules) s.src (F.one s) s.dst := by
  have h := (F.insert s.rule).runs.whisker s.left s.right
  rw [F.src,F.dst] at h
  exact h

theorem run (h : Run x l y) : Run (P := B.rules) x (F.expand l) y := by
  induction h with
  | nil => exact .nil _
  | @cons x y a l e _ ih => subst x; exact (F.placed a).append ih

def path (p : Path A.rules) : Path B.rules := ⟨p.src,p.dst,F.expand p.steps,F.run p.runs⟩

@[simp] theorem path_box (a : A.Box) : F.path (Path.box A.rules a) = F.insert a := by
  have e : F.expand (Path.box A.rules a).steps = (F.insert a).steps := by
    change frame [] [] (F.insert a).steps ++ [] = _
    exact (List.append_nil _).trans (frame_nil _)
  exact Path.ext ((Path.src_box A.rules a).trans (F.src a).symm)
    ((Path.dst_box A.rules a).trans (F.dst a).symm) e

noncomputable def assign : Assignment A.rules (free B.rules) :=
  ⟨fun a => Cell.ofPath (F.insert a),F.src,F.dst⟩

noncomputable def act (a : Cell A.rules) : Cell B.rules := F.assign.value a

theorem act_one (s : Step A.rules) :
    F.assign.step s = Cell.ofPath (P := B.rules) ⟨s.src,s.dst,F.one s,F.placed s⟩ := by
  change ((Cell.id (P := B.rules) s.left).tensor (Cell.ofPath (F.insert s.rule))).tensor (Cell.id s.right) = _
  unfold Cell.id
  rw [Cell.tensor_mk,Cell.tensor_mk]
  apply Cell.eq.mpr
  constructor
  · simp only [Path.tensor,Path.id,F.src,Step.src]
  · simp [Path.tensor,Path.id,one,frame,Step.pad,Function.comp_def]
    exact .refl _

@[simp] theorem act_mk (p : Path A.rules) :
    F.act (Cell.ofPath p) = Cell.ofPath (F.path p) := by
  rcases p with ⟨x,y,l,r⟩
  induction r with
  | nil => rfl
  | @cons x y a l e h ih =>
    subst x
    rw [Cell.split rfl h]
    unfold act at *
    rw [F.assign.extends_value.seq _ _ rfl,F.assign.eval_one,F.act_one,ih]
    exact Cell.seq_mk _ _ rfl

theorem maps (e : Exchange l k) (h : Run x l y) : Exchange (F.expand l) (F.expand k) := by
  have g := congrArg F.act ((Cell.eq (p := ⟨x,y,l,h⟩)
    (q := ⟨x,y,k,e.preserves.mp h⟩)).mpr ⟨rfl,e⟩)
  rw [act_mk,act_mk] at g
  exact (Cell.eq.mp g).2

def comp (G : Fill B C) : Fill A C := ⟨fun a => G.path (F.insert a),F.src,F.dst⟩

@[simp] theorem expand_comp (G : Fill B C) (l : History A.rules) :
    (F.comp G).expand l = G.expand (F.expand l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [cons,cons,append,ih,one,one,framed]
    rfl

@[simp] theorem path_comp (G : Fill B C) (p : Path A.rules) :
    (F.comp G).path p = G.path (F.path p) := by
  exact Path.ext rfl rfl (F.expand_comp G p.steps)

@[simp] theorem act_comp (G : Fill B C) (a : Cell A.rules) :
    (F.comp G).act a = G.act (F.act a) := by
  obtain ⟨p,rfl⟩ := a.rep
  simp

theorem ext {F G : Fill A B} (h : ∀ a, F.insert a = G.insert a) : F = G := by
  cases F
  cases G
  simp only [mk.injEq]
  exact funext h

def unit (A : Signature E) : Fill A A :=
  ⟨Path.box A.rules,Path.src_box A.rules,Path.dst_box A.rules⟩

@[simp] theorem expand_unit (l : History A.rules) : (unit A).expand l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cons,ih]
    simp [unit,one,Path.box,Path.ofStep,frame,Step.pad]

@[simp] theorem path_unit (p : Path A.rules) : (unit A).path p = p := Path.ext rfl rfl (expand_unit p.steps)

@[simp] theorem act_unit (a : Cell A.rules) : (unit A).act a = a := by
  obtain ⟨p,rfl⟩ := a.rep
  simp

theorem assoc (G : Fill B C) (H : Fill C D) : (F.comp G).comp H = F.comp (G.comp H) :=
  ext fun a => (G.path_comp H (F.insert a)).symm

end Fill
end WeakUnits.Rewriting
