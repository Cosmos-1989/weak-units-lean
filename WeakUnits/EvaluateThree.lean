module
public import WeakUnits.EvaluateSquare

@[expose] public section

/-! # Evaluation descends from histories to three-arrows -/
namespace WeakUnits.Rewriting.Assign3
open Cube
variable {P : Rules} {Z : Three P} {M : Strict3 P.Edge} (F : Assign3 Z M)
  {x y z : Cell P} {l k : Steps3 Z}

noncomputable def eval (l : Steps3 Z) (y : Cell P) :=
  l.foldr (fun a r => M.top (F.step a) r) (M.e.app (F.low.value y))

@[simp] theorem eval_nil (y : Cell P) : F.eval [] y = M.e.app (F.low.value y) := rfl
@[simp] theorem eval_cons (a : Action Z) (l : Steps3 Z) (y : Cell P) :
    F.eval (a::l) y = M.top (F.step a) (F.eval l y) := rfl

theorem endpoints (h : Run3 x l y) :
    M.s.app (F.eval l y) = F.low.value x ∧ M.t.app (F.eval l y) = F.low.value y := by
  induction h with
  | nil => exact ⟨M.se _,M.te _⟩
  | @cons x y a l e _ ih =>
    have k := (F.step_dst a).trans ih.1.symm
    rw [eval_cons,M.source k,M.target k,F.step_src,e]
    exact ⟨rfl,ih.2⟩

theorem assoc_eval {a b : Action Z} (e : a.atSide true = b.atSide false)
    (h : Run3 (b.atSide true) l y) :
    F.eval (a::b::l) y = M.top (M.top (F.step a) (F.step b)) (F.eval l y) := by
  have k := (F.step_dst a).trans ((congrArg F.low.value e).trans (F.step_src b).symm)
  exact (M.assoc k ((F.step_dst b).trans (F.endpoints h).1.symm)).symm

theorem shift (h : Run3 x l y) (e : Shift l k) : F.eval l y = F.eval k y := by
  induction e generalizing x with
  | @first a b c d l m =>
    have t := (Run3.cons_iff.mp (Run3.cons_iff.mp h).2).2
    rw [F.assoc_eval m.middle.meet t,F.assoc_eval m.reverse.middle.meet (m.finish.meet.symm ▸ t),
      F.swap m]
  | later a _ ih =>
    rw [eval_cons,eval_cons,ih (Run3.cons_iff.mp h).2]

theorem exchange (h : Run3 x l y) (e : Exchange3 l k) : F.eval l y = F.eval k y := by
  induction e with
  | refl => rfl
  | step m _ ih => exact (F.shift h m).trans (ih (m.preserves h))

theorem append (h : Run3 x l y) (g : Run3 y k z) :
    F.eval (l ++ k) z = M.top (F.eval l y) (F.eval k z) := by
  induction h with
  | nil =>
    rw [List.nil_append,eval_nil,← (F.endpoints g).1,M.left]
  | @cons x y a l e t ih =>
    rw [List.cons_append,eval_cons,eval_cons,ih g,
      M.assoc ((F.step_dst a).trans (F.endpoints t).1.symm)
        ((F.endpoints t).2.trans (F.endpoints g).1.symm)]

noncomputable def value : Cell3 Z → M.high.hom :=
  Quotient.lift (fun p : Path3 Z => F.eval p.steps p.dst) (by
    intro p q h
    rw [← Path3.end_eq h]
    exact F.exchange p.runs h.2)

theorem value_mk (p : Path3 Z) : F.value (Cell3.ofPath p) = F.eval p.steps p.dst := rfl

theorem value_src (a : Cell3 Z) : M.s.app (F.value a) = F.low.value a.src := by
  obtain ⟨p,rfl⟩ := a.rep
  exact (F.endpoints p.runs).1

theorem value_dst (a : Cell3 Z) : M.t.app (F.value a) = F.low.value a.dst := by
  obtain ⟨p,rfl⟩ := a.rep
  exact (F.endpoints p.runs).2

theorem value_id (x : Cell P) : F.value (Cell3.id x) = M.e.app (F.low.value x) := rfl

theorem value_single (a : Action Z) : F.value (Cell3.single a) = F.step a := by
  change M.top (F.step a) (M.e.app (F.low.value (a.atSide true))) = _
  rw [← F.step_dst,M.right]

theorem value_seq {a b : Cell3 Z} (h : a.dst = b.src) :
    F.value (a.seq b) = M.top (F.value a) (F.value b) := by
  obtain ⟨p,rfl⟩ := a.rep
  obtain ⟨q,rfl⟩ := b.rep
  rw [Cell3.seq_mk _ _ h]
  exact F.append p.runs (show Run3 p.dst q.steps q.dst by
    rw [show p.dst = q.src from h]; exact q.runs)

end WeakUnits.Rewriting.Assign3
