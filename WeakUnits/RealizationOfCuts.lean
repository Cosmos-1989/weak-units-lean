module
public import WeakUnits.LabelledCuts

@[expose] public section

/-! # Assembling interval labels into actual pure vertical divisions -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

namespace CutChain
variable {a b c : CutChain x n}

namespace Listing
variable (s : Listing a)

abbrev label (j : Fin s.size) : Tile G :=
  (a.term (s.marked j.val _) (s.marked (j.val+1) _) (s.inc.step j)).choose

theorem label_eq (j : Fin s.size) :
    a.part (s.index.atV j.val (Nat.le_of_lt j.isLt)) (s.index.atV (j.val+1) j.isLt) =
      cell (s.label j) :=
  (a.term (s.marked _ _) (s.marked _ _) (s.inc.step j)).choose_spec

theorem links : Band.Linked (N := Band.last G) (X := s.shape.outer) s.label := by
  intro i h
  have q := s.inc _ _ (Nat.le_of_lt (Nat.lt_of_succ_lt h)) h
    (Nat.lt_succ_of_lt (Nat.lt_succ_self i))
  obtain ⟨z,k⟩ := a.term (s.marked _ _) (s.marked _ _) q
  have l := a.glue (s.marked i (Nat.le_of_lt (Nat.lt_of_succ_lt h))) (s.marked (i+1)
    (Nat.lt_of_succ_lt h)) (s.marked (i+2) h) (Nat.le_of_lt (s.inc.step ⟨i,Nat.lt_of_succ_lt h⟩))
      (Nat.le_of_lt (s.inc.step ⟨i+1,h⟩))
  rw [k,s.label_eq ⟨i,Nat.lt_of_succ_lt h⟩,s.label_eq ⟨i+1,h⟩] at l
  exact (Stage.factor l).vertical.2.1

def strip : Strip G s.shape.shape :=
  (Band.build (N := Band.last G) (X := s.shape.outer) s.shape.positive s.label s.links).choose

theorem entry (i : Fin s.size) : boxes s.strip i = s.label i :=
  (Band.build (N := Band.last G) (X := s.shape.outer) s.shape.positive s.label s.links).choose_spec i

theorem reads (h : i < j) (k : j ≤ s.size) :
    a.part (s.index.atV i (Nat.le_trans (Nat.le_of_lt h) k)) (s.index.atV j k) =
      cell (portion s.strip h k) := by
  induction h with
  | refl =>
    erw [portion_one,s.entry]
    exact s.label_eq ⟨i,k⟩
  | @step m p ih =>
    have t := s.inc _ _ (Nat.le_trans (Nat.le_of_lt p) (Nat.le_of_lt k)) (Nat.le_of_lt k) p
    rw [← a.glue (s.marked _ _) (s.marked _ _) (s.marked _ _) (Nat.le_of_lt t)
      (Nat.le_of_lt (s.inc.step ⟨m,k⟩)),ih,s.label_eq ⟨m,k⟩,← s.entry]
    exact Stage.down (portion_last s.strip p k)

theorem result_eq : result s.shape s.strip = x := by
  have e := s.reads (Nat.lt_trans Nat.zero_lt_one s.long) (Nat.le_refl _)
  change a.part s.index.first s.index.last = _ at e
  rw [s.active.1,s.active.2,a.full] at e
  exact (Stage.cell.inj e).symm

def division : Division x := ⟨s.shape,s.long,s.strip,s.result_eq⟩

end Listing

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
