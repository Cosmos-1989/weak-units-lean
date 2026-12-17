module
public import WeakUnits.WordCategory

@[expose] public section

/-!
# Evaluating histories

An assignment of arrows to individual boxes suffices. Agreement on an
elementary exchange follows from the interchange law in the target,
including the exterior identity whiskers.
-/
namespace WeakUnits.Rewriting
variable {P : Rules} {A : Algebra P.Edge} {E : Type}

namespace Algebra
variable (M : Algebra E)

def pad (u v : List E) (a : M.hom) := M.tensor (M.tensor (M.id u) a) (M.id v)

@[simp] theorem src_pad (u v : List E) (a : M.hom) :
    M.src (M.pad u v a) = u ++ M.src a ++ v := by
  rw [pad,M.src_tensor,M.src_tensor,M.src_id,M.src_id]

@[simp] theorem dst_pad (u v : List E) (a : M.hom) :
    M.dst (M.pad u v a) = u ++ M.dst a ++ v := by
  rw [pad,M.dst_tensor,M.dst_tensor,M.dst_id,M.dst_id]

theorem pad_pad (p q u v : List E) (a : M.hom) :
    M.pad p q (M.pad u v a) = M.pad (p ++ u) (v ++ q) a := by
  simp only [pad,← M.tensor_id,M.horizontal]

theorem pad_id (u v x : List E) : M.pad u v (M.id x) = M.id (u ++ x ++ v) := by
  rw [pad,M.tensor_id,M.tensor_id]

theorem pad_seq (u v : List E) {a b : M.hom} (e : M.dst a = M.src b) :
    M.pad u v (M.seq a b) = M.seq (M.pad u v a) (M.pad u v b) := by
  have i (x) : M.dst (M.id x) = M.src (M.id x) := by rw [M.dst_id,M.src_id]
  have p (x) : M.seq (M.id x) (M.id x) = M.id x := by
    simpa only [M.src_id] using M.left (M.id x)
  have t : M.dst (M.tensor (M.id u) a) = M.src (M.tensor (M.id u) b) := by
    rw [M.dst_tensor,M.src_tensor,i,e]
  simp only [pad,← M.interchange t (i v),← M.interchange (i u) e,p]

theorem tensor_seq (a b : M.hom) :
    M.tensor a b = M.seq (M.tensor a (M.id (M.src b))) (M.tensor (M.id (M.dst a)) b) := by
  rw [← M.interchange (M.src_id (M.dst a)).symm (M.dst_id (M.src b)),M.right,M.left]

theorem other_seq (a b : M.hom) :
    M.tensor a b = M.seq (M.tensor (M.id (M.src a)) b) (M.tensor a (M.id (M.dst b))) := by
  rw [← M.interchange (M.dst_id (M.src a)) (M.src_id (M.dst b)).symm,M.left,M.right]

end Algebra

structure Assignment (P : Rules) (A : Algebra P.Edge) where
  gen : P.Box → A.hom
  src : ∀ b, A.src (gen b) = P.input b
  dst : ∀ b, A.dst (gen b) = P.output b

namespace Assignment
variable (F : Assignment P A) {l k : History P} {x y z : Word P}

def step (a : Step P) := A.pad a.left a.right (F.gen a.rule)

theorem src_step (a : Step P) : A.src (F.step a) = a.src := by rw [step,A.src_pad,F.src]; rfl
theorem dst_step (a : Step P) : A.dst (F.step a) = a.dst := by rw [step,A.dst_pad,F.dst]; rfl

theorem exchange (u v w : Word P) (a b : P.Box) :
    A.seq (F.step (NW u v w a b)) (F.step (SE u v w a b)) =
    A.seq (F.step (NE u v w a b)) (F.step (SW u v w a b)) := by
  have t := (A.tensor_seq (A.pad u v (F.gen a)) (A.tensor (F.gen b) (A.id w))).symm.trans
    (A.other_seq _ _)
  simp only [A.src_pad,A.dst_pad,A.src_tensor,A.dst_tensor,A.src_id,A.dst_id,F.src,F.dst] at t
  simpa only [step,NW,NE,SW,SE,Algebra.pad,← A.tensor_id,A.horizontal] using t

def eval : History P → Word P → A.hom
  | [], z => A.id z
  | a::s, z => A.seq (F.step a) (eval s z)

theorem endpoints (h : Run x l y) :
    A.src (F.eval l y) = x ∧ A.dst (F.eval l y) = y := by
  induction h with
  | nil => exact ⟨A.src_id _,A.dst_id _⟩
  | @cons x y a l e _ ih =>
    have h := (F.dst_step a).trans ih.1.symm
    exact ⟨(A.src_seq h).trans ((F.src_step _).trans e.symm),(A.dst_seq h).trans ih.2⟩

theorem eval_append (a : Run x l y) (b : Run y k z) :
    F.eval (l ++ k) z = A.seq (F.eval l y) (F.eval k z) := by
  induction a with
  | nil =>
    have e := A.left (F.eval k z)
    rw [(F.endpoints b).1] at e
    exact e.symm
  | @cons x y r l _ h ih =>
    simp only [List.cons_append,eval,ih b]
    exact (A.assoc ((F.dst_step r).trans (F.endpoints h).1.symm)
      ((F.endpoints h).2.trans (F.endpoints b).1.symm)).symm

theorem eval_frame (a : Run x l y) (u v : Word P) :
    F.eval (frame u v l) (u ++ y ++ v) = A.pad u v (F.eval l y) := by
  induction a with
  | nil => exact (A.pad_id _ _ _).symm
  | @cons x y r l _ h ih =>
    change A.seq (F.step (Step.pad u v r)) (F.eval (frame u v l) _) = A.pad u v (A.seq _ _)
    rw [ih,A.pad_seq u v ((F.dst_step r).trans (F.endpoints h).1.symm)]
    exact congrArg (fun d => A.seq d _) (A.pad_pad _ _ _ _ _).symm

theorem eval_pair {a b : Step P} (h : Run x [a,b] y) :
    F.eval [a,b] y = A.seq (F.step a) (F.step b) := by
  have e := A.right (F.step b)
  rw [F.dst_step,(Run.empty.mp (Run.cons_iff.mp (Run.cons_iff.mp h).2).2)] at e
  exact congrArg (A.seq _) e

theorem invariant (p : Exchange l k) (h : Run x l y) :
    F.eval l y = F.eval k y := by
  induction p with
  | refl => rfl
  | symm p ih => exact (ih (p.preserves.mpr h)).symm
  | trans p _ ih jh => exact (ih h).trans (jh (p.preserves.mp h))
  | swap s t u v w a b =>
    obtain ⟨i,l,r⟩ := Run.split h
    have e := Exchange.swap [] t u v w a b
    have r' := e.preserves.mp r
    simp only [List.nil_append] at r'
    rw [F.eval_append l r,F.eval_append l r']
    apply congrArg
    obtain ⟨j,p,q⟩ := Run.split (l := [NW u v w a b,SE u v w a b]) (k := t) r
    have p' := (Exchange.swap [] [] u v w a b).preserves.mp p
    simp only [List.nil_append] at p'
    exact (F.eval_append p q).trans ((congrArg (fun z => A.seq z (F.eval t y))
      ((F.eval_pair p).trans ((F.exchange u v w a b).trans (F.eval_pair p').symm))).trans
        (F.eval_append p' q).symm)

def value : Cell P → A.hom := Quotient.lift (fun p : Path P => F.eval p.steps p.dst)
  (by
    intro p q h
    change Path.agree p q at h
    rw [← Path.end_eq h]
    exact F.invariant h.2 p.runs)

end Assignment
end WeakUnits.Rewriting
