module
public import WeakUnits.CutInterchange

@[expose] public section

/-! # A seam is determined by the number of inputs on its left -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {x y z t r s u v a b c f g l m : Piece V}

namespace Cuts
variable {P Q R T : Cuts V}

variable (D : Widths U)

def Rigid (P : Cuts V) := ∀ ⦃x y u v⦄, P x y → P u v →
  D.len x.src = D.len u.src → x = u ∧ y = v

theorem rigid_stack (p : Rigid D P) (q : Rigid D Q) : Rigid D (Stack P Q) := by
  rintro _ _ _ _ ⟨e,f,u,v⟩ ⟨i,j,s,t⟩ w
  rw [u.vertical.1,s.vertical.1] at w
  obtain ⟨rfl,rfl⟩ := p e i w
  obtain ⟨rfl,rfl⟩ := q f j (congrArg D.len (u.vertical.2.1.symm.trans s.vertical.2.1))
  exact ⟨u.unique s,v.unique t⟩

theorem rigid_across (l : Sound P x) (p : Rigid D P) (q : Rigid D Q) :
    Rigid D (Across x y P Q) := by
  intro a b c f u v e
  cases u with
  | middle =>
    cases v with
    | middle => exact ⟨rfl,rfl⟩
    | left k => exact (Nat.ne_of_lt (D.short_left (l k).horizontal.1) e.symm).elim
    | right _ k => exact (Nat.ne_of_lt (D.short_left k.horizontal.1) e).elim
  | left i j =>
    have t := D.short_left (l i).horizontal.1
    cases v with
    | middle => omega
    | left s m =>
      obtain ⟨rfl,rfl⟩ := p i s e
      exact ⟨rfl,j.unique m⟩
    | right _ k =>
      have := D.short_left k.horizontal.1
      omega
  | right i j =>
    have t := D.short_left j.horizontal.1
    cases v with
    | middle => omega
    | left k =>
      have := D.short_left (l k).horizontal.1
      omega
    | right s m =>
      have a := D.add j.horizontal.1
      have b := D.add m.horizontal.1
      obtain ⟨rfl,rfl⟩ := q i s (by omega)
      exact ⟨j.unique m,rfl⟩

end Cuts

end
end WeakUnits.Cells.Plane
