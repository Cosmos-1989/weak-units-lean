module
public import WeakUnits.FocusValidity

@[expose] public section

/-! # Restriction and uniqueness of the marked cut inside a vertical factor -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}

open Band

namespace Focus
open Stage
variable (W : Weight G) (after : Bool)

def inside (x : Tile G) : Prop :=
  holds W after x ∧ 0 < index W after x ∧ index W after x < area x

theorem split (h : inside W after x) :
    ∃ a b, Vt a b x ∧ area a = index W after x := by
  obtain ⟨e,u,v⟩ := h
  unfold holds Valid at e
  unfold index at u v ⊢
  cases k : (locate W after x).1 with
  | blank => rw [k] at u; exact (Nat.lt_irrefl _ u).elim
  | failed => rw [k] at u; exact (Nat.lt_irrefl _ u).elim
  | cell y =>
    rw [k] at e v
    cases l : (locate W after x).2 with
    | blank =>
      rw [l,Stage.right] at e
      cases e
      exact (Nat.lt_irrefl _ v).elim
    | failed => rw [l,Stage.zero] at e; contradiction
    | cell z =>
      rw [l] at e
      exact ⟨y,z,factor e,rfl⟩

theorem equal_cut (h : holds W after z) (p : Vt x y z) (k : area x = index W after z) :
    locate W after z = (cell x,cell y) := by
  by_cases i : W.count x = 0
  · have j := (right_part W after p i).mp h
    have r := index_right W after p i h
    have m : index W after y = 0 := by omega
    obtain ⟨l,t⟩ := zero_side j m
    rw [vertical W after p,i,grow,ite_eq_left rfl,l,t]
    rfl
  have j := (left_part W after p i).mp h
  obtain ⟨l,t⟩ := end_side j ((index_left W after p i).symm.trans k.symm)
  rw [vertical W after p,grow,ite_eq_right i,l,t]
  rfl

theorem unique (h : holds W after z) (p : Vt x y z) (q : Vt a b z)
    (k : area x = index W after z) (l : area a = index W after z) : x = a ∧ y = b := by
  have e := (equal_cut W after h p k).symm.trans (equal_cut W after h q l)
  cases e
  exact ⟨rfl,rfl⟩

theorem earlier (h : holds W after z) (p : Vt x y z) (q : index W after z < area x) :
    holds W after x ∧ index W after z = index W after x := by
  by_cases i : W.count x = 0
  · have := index_right W after p i h
    omega
  exact ⟨(left_part W after p i).mp h,index_left W after p i⟩

theorem later (h : holds W after z) (p : Vt x y z) (q : area x < index W after z) :
    holds W after y ∧ index W after z = area x + index W after y := by
  by_cases i : W.count x = 0
  · exact ⟨(right_part W after p i).mp h,index_right W after p i h⟩
  have := bound W after ((left_part W after p i).mp h)
  rw [index_left W after p i] at q
  omega

end Focus

end
end WeakUnits.Cells.Plane
