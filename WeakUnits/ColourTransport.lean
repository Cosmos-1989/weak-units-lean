module
public import WeakUnits.ColourInterchange

@[expose] public section

/-! # Reversing the two labellings while keeping the same wire colours -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type} {D : Widths U}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

namespace Gate
open Expression
variable (F : Gate D C G K) {w : U.Ends}

def run (x : Tile G) : Trace C K :=
  Quotient.lift F.raw (fun _ _ e => F.invariant e) x.val

theorem rigid (x : Tile G) : Fits D x (F.run x) := by
  rcases x with ⟨w,x⟩
  exact Quotient.inductionOn x F.fits

theorem gen (g : G w) : F.run (Tile.symbol g) = F.unit g := rfl

theorem tensor (p : H x y z) : F.run z = Tensor (F.run x) (F.run y) := by
  cases p with | join p x y => exact Quotient.inductionOn₂ x y fun _ _ => rfl

theorem stack (p : Vt x y z) : F.run z = Stack (F.run x) (F.run y) := by
  cases p with | join p x y => exact Quotient.inductionOn₂ x y fun _ _ => rfl

theorem across (p : H x y z) (q : H a b c) (l : F.run x i₀ o₀ a) (r : F.run y i₁ o₁ b) :
    F.run z (i₀ ++ i₁) (o₀ ++ o₁) c := by
  rw [F.tensor p]
  exact .mk l r q

theorem down (p : Vt x y z) (q : Vt a b c) (l : F.run x i₀ h a) (r : F.run y h o₀ b) :
    F.run z i₀ o₀ c := by
  rw [F.stack p]
  exact .mk l r q

theorem swap (h : F.run x i₀ o₀ a) : F.flip.run a i₀ o₀ x := by
  revert i₀ o₀ a
  refine Tile.induction (F := fun x => ∀ {i o a}, F.run x i o a → F.flip.run a i o x)
    ?_ ?_ ?_ x
  · intro w g i o a h
    obtain ⟨k,t,rfl⟩ := h
    exact ⟨g,t,rfl⟩
  · intro x y z p u v i o a h
    rw [F.tensor p] at h
    obtain ⟨l,r,q⟩ := h
    exact F.flip.across q p (u l) (v r)
  intro x y z p u v i o a h
  rw [F.stack p] at h
  obtain ⟨l,r,q⟩ := h
  exact F.flip.down q p (u l) (v r)

theorem swap_iff : F.run x i₀ o₀ a ↔ F.flip.run a i₀ o₀ x :=
  ⟨F.swap,F.flip.swap⟩

end Gate

end Wiring

end
end WeakUnits.Cells.Plane
