module
public import WeakUnits.HorizontalLifts

@[expose] public section

/-! # Vertical homotopy inverses from levelwise inverses between fibrant diagrams -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}
variable {T : Space.{0} n} {X : Space.{v} (n+1)} {Y : Space.{w} (n+1)}
    {f : Hom X Y} {V : Part T}

theorem paths {g : Hom X Y} (l : Homotopic f g) (m : Nat) :
    Homotopic (level f m) (level g m) := by
  induction l with
  | edge h => exact .edge (A := layer X m) (level h m)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem inverse (h : Invertible f) (m : Nat) : Invertible (level f m) := by
  obtain ⟨s,l,r⟩ := h
  exact ⟨level s m,paths l m,paths r m⟩

theorem invertible_of_fibre (h : FibreMap f) (l : ∀ m, Invertible (level f m)) :
    Trivial f := by
  apply trivial h
  intro m
  obtain ⟨s,i,j⟩ := l m
  exact (fibre h m).trivial s (fun b => i.pre b) j.symm

theorem fibrant (h : Fibrant X) (m : Nat) : Fibrant (layer X m) :=
  fibre h m

end Rows

theorem Anodyne.invertible {X Y : Space.{1} n} {i : Hom X Y}
    (h : Anodyne i) (a : Fibrant X) (b : Fibrant Y) : Invertible i := by
  obtain ⟨s,l⟩ := h.extend a (Hom.id X)
  have k : Homotopic (Hom.id X) (i.comp s) := by rw [l]; exact .refl _
  exact ⟨s,k,h.reflect b (k.post i)⟩

theorem invertible_of_layers {X Y : Space.{1} (n+1)} {f : Hom X Y}
    (a : Fibrant X) (b : Fibrant Y) (h : ∀ m, Invertible (Rows.level f m)) :
    Invertible f := by
  have r : FibreMap (Tree.down Cylinder f) := Tree.right _ _ _
  have j := Anodyne.invertible (anodyne_up f) a (r.domain b)
  have v : Trivial (Tree.down Cylinder f) :=
    Rows.invertible_of_fibre r (fun m => (Rows.inverse j m).cancel_left (h m))
  exact j.comp v.invertible

end
end WeakUnits.Rezk.Kan
