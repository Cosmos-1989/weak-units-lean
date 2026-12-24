module
public import WeakUnits.ColourDeterminism

@[expose] public section

/-! # A deterministic wire decoration lifts vertical products under projection -/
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

def Visible (a : Tile K) := ∃ x i o, F.run x i o a

structure Projection (F : Gate D C G K) (f : Subst K G) : Prop extends F.Functional where
  erases : ∀ {w} {g : G w} {a i o}, F.gate g i o a → f.act (Tile.symbol a) = Tile.symbol g

variable {F : Gate D C G K} {f : Subst K G}

theorem inverse_v (h : F.run x i₀ o₀ c) (p : Vt a b c) :
    ∃ u v m, Vt u v x ∧ F.run u i₀ m a ∧ F.run v m o₀ b := by
  have k := F.swap h
  rw [F.flip.stack p] at k
  obtain ⟨l,r,q⟩ := k
  exact ⟨_,_,_,q,F.flip.swap l,F.flip.swap r⟩

namespace Projection
variable (π : Projection F f)
include π

theorem project (h : F.run x i₀ o₀ a) : f.act a = x := by
  revert i₀ o₀ a
  refine Tile.induction (F := fun x => ∀ {i o a}, F.run x i o a → f.act a = x) ?_ ?_ ?_ x
  · intro w g i o a h
    obtain ⟨k,t,rfl⟩ := h
    exact π.erases t
  · intro x y z p u v i o a h
    rw [F.tensor p] at h
    obtain ⟨l,r,q⟩ := h
    have k := f.products q
    rw [u l,v r] at k
    exact k.unique p
  intro x y z p u v i o a h
  rw [F.stack p] at h
  obtain ⟨l,r,q⟩ := h
  have k := f.products q
  rw [u l,v r] at k
  exact k.unique p

theorem cut (h : F.run x i₀ o₀ c) (p : Vt a b c) :
    ∃ m, F.run (f.act a) i₀ m a ∧ F.run (f.act b) m o₀ b := by
  obtain ⟨_,_,_,_,l,r⟩ := inverse_v h p
  exact ⟨_,π.project l ▸ l,π.project r ▸ r⟩

theorem lifts : f.Lifts F.Visible where
  closed := by
    rintro _ _ _ p ⟨_,_,_,h⟩
    obtain ⟨_,_,_,_,l,r⟩ := inverse_v h p
    exact ⟨⟨_,_,_,l⟩,⟨_,_,_,r⟩⟩
  exists_pair := by
    rintro _ _ _ p ⟨_,_,_,h⟩
    rw [π.project h] at p
    rw [F.stack p] at h
    obtain ⟨l,r,q⟩ := h
    exact ⟨_,_,q,π.project l,π.project r⟩
  unique := by
    rintro _ _ _ _ _ p q ⟨_,_,_,h⟩ u v
    obtain ⟨_,l,r⟩ := π.cut h p
    obtain ⟨_,m,n⟩ := π.cut h q
    rw [u] at l
    rw [v] at r
    obtain ⟨e,g⟩ := π.toFunctional.deterministic l m rfl
    exact ⟨g,(π.toFunctional.deterministic r n e).2⟩

end Projection

end Gate

end Wiring

end
end WeakUnits.Cells.Plane
