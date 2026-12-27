module
public import WeakUnits.AssembleSlide
public import WeakUnits.PaddedComparisonData

@[expose] public section

/-! # Reduction of labelled padding to equations on actual tiles -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address PathCode Ribbon
namespace Comparison
variable {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}

theorem contracts_of_slides
    (r : ∀ {G : (paths E).Ends → Type} (p : Alphabet.Word (two G)),
      Seamless (readDisk p) → 2 ≤ number (widths E) (readDisk p) →
      ∃ (M : Nat) (s : Construction.Ends p),
        Nonempty (TileSlide (Construction.substitution p M s) (Construction.subject p))) :
    ContractsPadding E := by
  intro G p h t
  obtain ⟨M,s,⟨d⟩⟩ := r p h t
  refine ⟨M,s,?_⟩
  apply Slide.contracts_large (p := name (widths E) p) d.slide
    (Construction.preserves p M s h) (widths E)
  rw [same_branches]
  exact t

end Comparison

end
end WeakUnits.Cells.Plane
