module
public import WeakUnits.DiagonalRetraction

@[expose] public section

/-! # Monotone retractions away from one or two missing vertices -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}

namespace JointHorn
open MG.Inner (horn)
open MG.Pin (Miss)
variable {i j t : Fin (n+1)}

def neighbor (_h : j ≠ i) : Fin (n+1) :=
  if l : j.val < i.val then ⟨j.val+1,by omega⟩ else ⟨j.val-1,by omega⟩

theorem nearer (h : j ≠ i) :
    (neighbor h).val = j.val+1 ∧ j.val < i.val ∨
    (neighbor h).val + 1 = j.val ∧ i.val < j.val := by
  unfold neighbor
  split
  · exact .inl ⟨rfl,by omega⟩
  right
  simp only
  omega

def remove (h : j ≠ i) : Delta n n where
  app k := if k = j then neighbor h else k
  mono x y a := by
    have u := nearer h
    split <;> split <;> omega

theorem avoid (h : j ≠ i) : Miss (remove h) j.val := by
  intro k
  have u := nearer h
  change (if k = j then neighbor h else k).val ≠ _
  split <;> omega

theorem keep (h : j ≠ i) (a : Delta k n) (d : Miss a j.val) :
    a.comp (remove h) = a := by
  apply Delta.ext
  intro x
  exact ite_eq_right (fun e => d x (congrArg Fin.val e))

theorem keep_other (h : t ≠ i) (a : Delta k n) (d : Miss a j.val)
    (e : (neighbor h).val ≠ j.val) : Miss (a.comp (remove h)) j.val := by
  intro x
  change (if a.app x = t then neighbor h else a.app x).val ≠ _
  split
  · exact e
  exact d x

theorem joint {a : Delta m n} {b : Delta k n} (l : j ≠ i) (r : t ≠ i)
    (u : Miss a j.val) (v : Miss b j.val) (w : Miss a t.val) (z : Miss b t.val) :
    ∃ d : Delta n n, Miss d j.val ∧ Miss d t.val ∧ a.comp d = a ∧ b.comp d = b := by
  by_cases e : (neighbor r).val = j.val
  · have h : (neighbor l).val ≠ t.val := by
      have x := nearer l
      have y := nearer r
      omega
    refine ⟨(remove r).comp (remove l),fun x => avoid l _,keep_other l _ (avoid r) h,?_,?_⟩
    · exact (congrArg (fun f => Delta.comp f (remove l)) (keep r a w)).trans (keep l a u)
    exact (congrArg (fun f => Delta.comp f (remove l)) (keep r b z)).trans (keep l b v)
  refine ⟨(remove l).comp (remove r),keep_other r _ (avoid l) e,fun x => avoid r _,?_,?_⟩
  · exact (congrArg (fun f => Delta.comp f (remove r)) (keep l a u)).trans (keep r a w)
  exact (congrArg (fun f => Delta.comp f (remove r)) (keep l b v)).trans (keep r b z)

end JointHorn
end Embedding
end
end WeakUnits.Rezk.Kan
