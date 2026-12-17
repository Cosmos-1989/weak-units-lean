module
public import WeakUnits.IntervalStrings
public import WeakUnits.EventBook

@[expose] public section

/-! # Nondegenerate simplices of the top hom categories -/
namespace WeakUnits.Interval
open Cutting Words
variable {C G : Type} {M : Model G C} {K : Book M} {A : Category C}
  {m n : Nat} {a : C}

structure Attached (K : Book M) (A : Category C) : Prop where
  graph : ∀ {x y z}, K.top.seq x y z ↔ A.Seq x y z
  zero : ∀ x, K.top.count x = 0 ↔ A.Idle x

namespace Chain

def Positive (p : Chain A n) := ∀ i, ¬ A.Idle (p.edge i)

theorem positive_cons (p : Chain A (n+1)) :
    p.Positive ↔ ¬ A.Idle (p.edge 0) ∧ p.tail.Positive := by
  refine ⟨fun h => ⟨h 0,fun i => h i.succ⟩,?_⟩
  rintro ⟨t,u⟩ i
  cases i using Fin.cases
  · exact t
  exact u _

theorem positive_part {p : Chain A n} (h : p.Positive) {i j : Nat} (l : i < j) (b : j ≤ n)
    (H : Attached K A) : ¬ A.Idle (p.part i j (Nat.le_of_lt l) b) := by
  have u := weight K.top (H.graph.mpr (p.join i (i+1) j (Nat.le_succ _) l b))
  intro e
  have zero := (H.zero _).mpr e
  exact h ⟨i,Nat.lt_of_lt_of_le l b⟩ ((H.zero _).mp (Nat.eq_zero_of_add_eq_zero_right
    (u.symm.trans zero)))

theorem product (p : Chain A (n+1)) (h : p.Positive) (H : Attached K A) :
    Product K.top p.edges p.total := by
  induction n with
  | zero =>
    have e : p.edges = [p.total] := by rw [edges_cons]; rfl
    rw [e]
    exact .one (Nat.pos_of_ne_zero (fun e => h 0 ((H.zero _).mp e)))
  | succ n ih =>
    rw [edges_cons]
    exact .more (Nat.pos_of_ne_zero (fun e => h 0 ((H.zero _).mp e)))
      (ih _ ((p.positive_cons.mp h).2)) (H.graph.mpr p.front)

theorem string (p : Chain A n) (h : p.Positive) (H : Attached K A) :
    StringOf K.top p.total p.edges := by
  cases n with
  | zero => exact .inl ⟨rfl,(H.zero _).mpr (p.idle _ _)⟩
  | succ n => exact .inr (p.product h H)

theorem realize (H : Attached K A) {l} (g : StringOf K.top a l) :
    ∃ p : Chain A l.length, p.total = a ∧ p.edges = l ∧ p.Positive := by
  rcases g with ⟨rfl,z⟩|h
  · refine ⟨point A (A.src a) 0,(show a = A.unit (A.src a) from (H.zero _).mp z).symm,
      rfl,fun i => Fin.elim0 i⟩
  induction h with
  | @one a t =>
    let p := point A (A.dst a) 0
    have h : A.dst a = A.src p.total := (A.src_unit _).symm
    refine ⟨cons a p h,A.right a,cons_edges h,((cons a p h).positive_cons).mpr ⟨?_,?_⟩⟩
    · rw [cons_head]; exact fun u => Nat.ne_of_gt t ((H.zero _).mpr u)
    exact fun i => Fin.elim0 i
  | @more a b c v t _ e ih =>
    obtain ⟨p,rfl,w,z⟩ := ih
    obtain ⟨f,o⟩ := H.graph.mp e
    refine ⟨cons a p f,o,?_,((cons a p f).positive_cons).mpr ⟨?_,z⟩⟩
    · rw [cons_edges,w]
    rw [cons_head]
    exact fun u => Nat.ne_of_gt t ((H.zero _).mpr u)

end Chain
end WeakUnits.Interval

namespace WeakUnits.Rewriting
open Interval
variable {P : Rules}

noncomputable def category₂ (P : Rules) : Category (Cell P) :=
  ⟨Word P,Cell.src,Cell.dst,Cell.id,Cell.seq,fun _ => rfl,fun _ => rfl,Cell.src_seq,Cell.dst_seq,
    Cell.left,Cell.right,Cell.assoc⟩

noncomputable def category₃ (Z : Three P) : Category (Cell3 Z) :=
  ⟨Cell P,Cell3.src,Cell3.dst,Cell3.id,Cell3.seq,fun _ => rfl,fun _ => rfl,Cell3.src_seq,Cell3.dst_seq,
    Cell3.left,Cell3.right,Cell3.assoc⟩

theorem attached₂ (P : Rules) : Attached (planeBook P) (category₂ P) :=
  ⟨Iff.rfl,Cell.zero_iff⟩

theorem attached₃ (Z : Three P) : Attached (spaceBook Z) (category₃ Z) :=
  ⟨Iff.rfl,Cell3.zero_iff⟩

end WeakUnits.Rewriting
