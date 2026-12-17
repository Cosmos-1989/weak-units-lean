module
public import WeakUnits.WordEvaluation

@[expose] public section

/-! # The universal property of histories modulo exchanges -/
namespace WeakUnits.Rewriting

variable {P : Rules} {A : Algebra P.Edge}

structure Extends (F : Assignment P A) (g : Cell P → A.hom) : Prop where
  source : ∀ a, A.src (g a) = a.src
  target : ∀ a, A.dst (g a) = a.dst
  unit : ∀ x, g (Cell.id x) = A.id x
  seq : ∀ a b, a.dst = b.src → g (a.seq b) = A.seq (g a) (g b)
  tensor : ∀ a b, g (a.tensor b) = A.tensor (g a) (g b)
  box : ∀ b, g (Cell.box P b) = F.gen b

namespace Assignment
variable (F : Assignment P A)

theorem eval_one (a : Step P) : F.value (Cell.ofPath (Path.ofStep a)) = F.step a := by
  change A.seq (F.step a) (A.id a.dst) = _
  rw [← F.dst_step a,A.right]

theorem eval_tensor (p q : Path P) :
    F.value (Cell.ofPath (p.tensor q)) = A.tensor (F.value (Cell.ofPath p)) (F.value (Cell.ofPath q)) := by
  have l := p.runs.whisker [] q.src
  have r := q.runs.whisker p.dst []
  simp only [List.append_nil,List.nil_append] at l r
  change F.eval (frame [] q.src p.steps ++ frame p.dst [] q.steps) (p.dst ++ q.dst) =
    A.tensor (F.eval p.steps p.dst) (F.eval q.steps q.dst)
  have l' := F.eval_frame p.runs [] q.src
  have r' := F.eval_frame q.runs p.dst []
  simp only [List.append_nil,List.nil_append,Algebra.pad,A.start,A.stop] at l' r'
  rw [F.eval_append l r,l',r',A.tensor_seq (F.eval p.steps p.dst) (F.eval q.steps q.dst),
    (F.endpoints p.runs).2,(F.endpoints q.runs).1]

theorem extends_value : Extends F F.value where
  source a := by
    obtain ⟨p,rfl⟩ := a.rep
    exact (F.endpoints p.runs).1
  target a := by
    obtain ⟨p,rfl⟩ := a.rep
    exact (F.endpoints p.runs).2
  unit _ := rfl
  seq := by
    intro a b e
    obtain ⟨p,rfl⟩ := a.rep
    obtain ⟨q,rfl⟩ := b.rep
    rw [Cell.seq_mk p q e]
    exact F.eval_append p.runs (show Run p.dst q.steps q.dst from by
      rw [show p.dst = q.src from e]; exact q.runs)
  tensor := by
    intro a b
    obtain ⟨p,rfl⟩ := a.rep
    obtain ⟨q,rfl⟩ := b.rep
    exact F.eval_tensor p q
  box b := by
    rw [Cell.box,Path.box,F.eval_one]
    simp only [step,Algebra.pad,A.start,A.stop]

end Assignment

namespace Cell

theorem padded_box (a : Step P) :
    ofPath (Path.ofStep a) = ((id a.left).tensor (box P a.rule)).tensor (id a.right) := by
  cases a with
  | mk u a v =>
    unfold Cell.box Cell.id
    rw [tensor_mk,tensor_mk]
    apply Cell.eq.mpr
    constructor
    · simp [Path.tensor,Path.id,Path.box,Path.ofStep,Step.src]
    · simp [Path.tensor,Path.id,Path.box,Path.ofStep,frame,Step.pad,Exchange.refl]

theorem split {x y : Word P} {a : Step P} {l : History P}
    (e : x = a.src) (h : Run a.dst l y) :
    ofPath ⟨x,y,a::l,.cons e h⟩ =
      (ofPath (Path.ofStep a)).seq (ofPath ⟨a.dst,y,l,h⟩) := by
  subst x
  rw [seq_mk _ _ rfl]
  rfl

end Cell

theorem Extends.unique {F : Assignment P A} {g : Cell P → A.hom} (h : Extends F g) :
    g = F.value := by
  funext c
  obtain ⟨⟨x,y,l,t⟩,rfl⟩ := c.rep
  induction t with
  | nil => exact h.unit _
  | @cons x y a l e r ih =>
    rw [Cell.split e r,h.seq _ _ rfl,F.extends_value.seq _ _ rfl,ih,F.eval_one,Cell.padded_box,
      h.tensor,h.tensor,h.unit,h.unit,h.box]
    rfl

/-- Freeness for functors fixing the object words. -/
theorem free_two (F : Assignment P A) :
    ∃ g, Extends F g ∧ ∀ f, Extends F f → f = g :=
  ⟨F.value,F.extends_value,fun _ e => e.unique⟩

end WeakUnits.Rewriting
