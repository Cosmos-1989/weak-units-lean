module
public import WeakUnits.HorizontalYoneda

@[expose] public section

/-! # The ordinal maps for a single repeated vertex -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Repeat
variable (i : Fin (m+1))

def dup : Delta (m+1) m where
  app j := ⟨if j.val ≤ i.val then j.val else j.val-1,by split <;> omega⟩
  mono a b e := by simp only [Fin.mk_le_mk]; split <;> split <;> omega

def cross : Delta 1 (m+1) where
  app j := ⟨i.val+j.val,by omega⟩
  mono _ _ h := by simp only [Fin.mk_le_mk]; omega

def low : Delta m (m+1) := Rows.skip ⟨i.val+1,by omega⟩
def high : Delta m (m+1) := Rows.skip ⟨i.val,by omega⟩

theorem dup_low : (low i).comp (dup i) = Delta.ident m := by
  apply Delta.ext
  intro j
  apply Fin.ext
  simp only [low,Rows.skip,dup,Delta.comp,Delta.ident,id]
  (repeat' split) <;> omega

theorem dup_high : (high i).comp (dup i) = Delta.ident m := by
  apply Delta.ext
  intro j
  apply Fin.ext
  simp only [high,Rows.skip,dup,Delta.comp,Delta.ident,id]
  (repeat' split) <;> omega

theorem dup_cross : (cross i).comp (dup i) = (Delta.drop 1).comp (Delta.point i) := by
  apply Delta.ext
  intro j
  apply Fin.ext
  simp only [cross,dup,Delta.comp,Delta.drop,Delta.point]
  split <;> omega

theorem low_inj : Function.Injective (low i).app := by
  intro a b h
  have e := congrArg (dup i).app h
  exact (congrArg (fun u => Delta.app u a) (dup_low i).symm).trans
    (e.trans (congrArg (fun u => Delta.app u b) (dup_low i)))

theorem cross_inj : Function.Injective (cross i).app := by
  intro a b h
  have e := congrArg Fin.val h
  simp only [cross] at e
  omega

def Short (a : Delta n m) := ∀ j k, (a.app j).val ≤ (a.app k).val+1

theorem short_dup {a : Delta n (m+1)} (h : Short a) : Short (a.comp (dup i)) := by
  intro j k
  have e := h j k
  simp only [Delta.comp,dup]
  split <;> split <;> omega

theorem lift_short {a : Delta n m} (h : Short a) :
    ∃ b : Delta n (m+1), Short b ∧ b.comp (dup i) = a := by
  by_cases e : ∀ j, (a.app j).val ≤ i.val
  · refine ⟨a.comp (low i),?_,congrArg (Delta.comp a) (dup_low i)⟩
    intro j k
    have t := h j k
    have u := e j
    have v := e k
    simp only [Delta.comp,low,Rows.skip]
    split <;> split <;> omega
  obtain ⟨z,t⟩ := not_forall.mp e
  refine ⟨a.comp (high i),?_,congrArg (Delta.comp a) (dup_high i)⟩
  intro j k
  have u := h z j
  have v := h z k
  have w := h j k
  simp only [Delta.comp,high,Rows.skip]
  split <;> split <;> omega

end Repeat

end MG

end
end WeakUnits.Rezk.Kan
