module
public import WeakUnits.SegalCut
public import WeakUnits.OuterOrdinalSupport

@[expose] public section

/-! # The trace of a union of faces on the face omitting a specified vertex -/

namespace WeakUnits.Rezk.Kan.MG.Inner
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row rowMap spine)
open PastingMonos (UnionSquare)
variable {m n k l r : Nat} {p q : Shape 1} {X : Space.{1} 1}
    {A B : Part (row n)} {S : Part (row m)} {c : Delta m n}
open Rows (skip)
open Pin (Miss)
variable {j : Fin (n+2)} {i : Fin (n+1)}

theorem skip_ne (j : Fin (n+2)) (u : Fin (n+1)) : ((skip j).app u).val ≠ j.val := by
  simp only [skip]
  split <;> omega

theorem skip_le (j : Fin (n+2)) (x y : Fin (n+1)) :
    (skip j).app x ≤ (skip j).app y ↔ x ≤ y := by
  simp only [skip,Fin.le_def]
  split <;> split <;> omega

theorem skip_inj (j : Fin (n+2)) : Function.Injective (skip j).app :=
  fun x y e => Fin.le_antisymm ((skip_le j x y).mp (Fin.le_of_eq e))
    ((skip_le j y x).mp (Fin.le_of_eq e.symm))

theorem preimage {l : Fin (n+2)} (h : l ≠ j) : ∃ t, (skip j).app t = l := by
  obtain ⟨d,e⟩ := Pin.Faces.factor (x := Delta.point l) j (fun _ b => h (Fin.ext b))
  exact ⟨d.app 0,congrArg (fun a => Delta.app a 0) e⟩

def thick (i : Fin (n+1)) (J : Fin (n+1) → Prop) : Part (row n) where
  has {p k} d := (cut i).has (p := p) (k := k) d ∨ ∃ b, J b ∧ Miss d b.val
  stable := by
    intro p q k l a s d h
    rcases h with h|⟨b,u,v⟩
    · exact .inl ((cut i).stable a s h)
    exact .inr ⟨b,u,fun k => v (a.1.app k)⟩

def without (J : Fin (n+2) → Prop) (j : Fin (n+2)) := fun b => J b ∧ b ≠ j

theorem misses (j : Fin (n+2)) (t : Delta k n) (u : Fin (n+1)) :
    Miss (t.comp (skip j)) ((skip j).app u).val ↔ Miss t u.val := by
  constructor
  · intro h l e
    exact h l (congrArg (fun i => ((skip j).app i).val) (Fin.ext e))
  intro h l e
  exact h l (congrArg Fin.val (skip_inj j (Fin.ext e)))

theorem cut_pre (j : Fin (n+2)) (i : Fin (n+1)) (t : Delta p.1 n) :
    (cut ((skip j).app i)).has (p := p) (k := k) (t.comp (skip j)) ↔
      (cut i).has (p := p) (k := k) t :=
  or_congr (forall_congr' fun l => skip_le j (t.app l) i)
    (forall_congr' fun l => skip_le j i (t.app l))

end
end WeakUnits.Rezk.Kan.MG.Inner
