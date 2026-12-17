module
public import WeakUnits.IntervalStrings

@[expose] public section

/-! # Assembling a composable family and restricting interval evaluations -/
namespace WeakUnits.Interval.Chain
open Pasting
variable {C D : Type} {A : Category C} {B : Category D} {n m : Nat}

def vertex (p : Chain A n) (i) (hi : i ≤ n) := A.src (p.part i i (Nat.le_refl _) hi)

theorem source (p : Chain A n) (i j h k) :
    A.src (p.part i j h k) = p.vertex i (Nat.le_trans h k) :=
  (p.join i i j (Nat.le_refl _) h k).src

theorem target (p : Chain A n) (i j h k) :
    A.dst (p.part i j h k) = p.vertex j k :=
  (p.join i j j h (Nat.le_refl _) k).1

theorem vertices (p : Chain A n) (i) (hi : i ≤ n) :
    p.part i i (Nat.le_refl _) hi = A.unit (p.vertex i hi) := p.idle i hi

theorem edge_src (p : Chain A n) (i : Fin n) :
    A.src (p.edge i) = p.vertex i.val (Nat.le_of_lt i.isLt) := p.source _ _ _ _

theorem edge_dst (p : Chain A n) (i : Fin n) :
    A.dst (p.edge i) = p.vertex (i.val+1) i.isLt := p.target _ _ _ _

theorem total_src (p : Chain A n) : A.src p.total = p.vertex 0 (Nat.zero_le _) :=
  p.source _ _ _ _

theorem total_dst (p : Chain A n) : A.dst p.total = p.vertex n (Nat.le_refl _) :=
  p.target _ _ _ _

structure Spokes (A : Category C) (n : Nat) where
  obj : ∀ i : Nat, i ≤ n → A.Obj
  arr : Fin n → C
  src : ∀ i, A.src (arr i) = obj i.val (Nat.le_of_lt i.isLt)
  dst : ∀ i, A.dst (arr i) = obj (i.val+1) i.isLt

namespace Spokes
variable (u : Spokes A n)

def rest (w : Spokes A (n+1)) : Spokes A n where
  obj i hi := w.obj (i+1) (Nat.succ_le_succ hi)
  arr i := w.arr i.succ
  src i := w.src i.succ
  dst i := w.dst i.succ

theorem exists_path : ∃ p : Chain A n, (∀ i, p.edge i = u.arr i) ∧
    ∀ i hi, p.vertex i hi = u.obj i hi := by
  induction n with
  | zero =>
    refine ⟨point A (u.obj 0 (Nat.le_refl _)) _,fun i => Fin.elim0 i,?_⟩
    intro i hi
    cases Nat.eq_zero_of_le_zero hi
    exact A.src_unit _
  | succ n ih =>
    obtain ⟨p,a,b⟩ := ih u.rest
    have k : A.dst (u.arr 0) = A.src p.total :=
      (u.dst 0).trans ((b 0 (Nat.zero_le _)).symm.trans p.total_src.symm)
    refine ⟨cons (u.arr 0) p k,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact cons_head k
      | succ i => exact a i
    intro i hi
    cases i with
    | zero => exact (A.src_unit _).trans (u.src 0)
    | succ i => exact b i (Nat.le_of_succ_le_succ hi)

noncomputable def build : Chain A n := u.exists_path.choose

theorem build_edge (i) : u.build.edge i = u.arr i := u.exists_path.choose_spec.1 i

theorem build_vertex (i hi) : u.build.vertex i hi = u.obj i hi := u.exists_path.choose_spec.2 _ _

end Spokes

theorem interval_induction (i j : Nat) (ij : i ≤ j) (hj : j ≤ n)
    (P : ∀ a b, a ≤ b → b ≤ n → Prop)
    (zero : ∀ a ha, P a a (Nat.le_refl _) ha)
    (next : ∀ a b h k, P a b h (Nat.le_of_lt k) → P a (b+1) (Nat.le.step h) k) :
    P i j ij hj := by
  induction ij with
  | refl => exact zero _ _
  | step e ih => exact next _ _ e hj (ih (Nat.le_of_lt hj))

theorem part_eq {p q : Chain A n} {i j ij hj} (base : p.vertex i (Nat.le_trans ij hj) =
    q.vertex i (Nat.le_trans ij hj)) (edges : ∀ k : Fin n, i ≤ k.val → k.val < j → p.edge k = q.edge k) :
    p.part i j ij hj = q.part i j ij hj := by
  induction ij with
  | refl => rw [p.vertices,q.vertices,base]
  | @step k h ih =>
    have e : p.edge ⟨k,hj⟩ = q.edge ⟨k,hj⟩ := edges _ h (Nat.lt_succ_self _)
    have r := ih (hj := Nat.le_of_lt hj) base (fun l u v => edges l u (Nat.lt_succ_of_lt v))
    rw [← (p.join i k (k+1) h (Nat.le_succ _) hj).2,← (q.join i k (k+1) h (Nat.le_succ _) hj).2,r]
    exact congrArg _ e

end WeakUnits.Interval.Chain
