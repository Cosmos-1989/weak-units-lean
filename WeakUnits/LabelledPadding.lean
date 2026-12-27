module
public import WeakUnits.DisplacementLaws

@[expose] public section

/-! # Labelled padding with a linear height bound and strict descent on every proper factor -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address PathCode Ribbon
variable {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}

namespace Ribbon.Construction
open Paths
variable (p : Alphabet.Word (two G)) (s : Ends p)

abbrev size := area (readDisk p) + 2

def pivot : Pivot (Tagged G) := ⟨subject p,s.initial,s.final,pair p s⟩

theorem size_eq : size p = (pivot p s).M := by
  change area (readDisk p) + 2 = area (readDisk (name (widths E) p)) + 2
  rw [same_area]

theorem displaced : Nonempty (TileSlide (substitution p (size p) s) (subject p)) := by
  rw [size_eq p s]
  exact ⟨(pivot p s).tileSlide⟩

theorem contracts (h : Seamless (readDisk p)) (t : 2 ≤ number (widths E) (readDisk p)) :
    ∃ j, Pasting.Homotopic (Bar.induced (Term.change (substitution p (size p) s).nerve
      (name (widths E) p))) (Bar.induced (Bar.fix (Term.presentations (name (widths E) p)) j)) := by
  obtain ⟨d⟩ := displaced p s
  apply Slide.contracts_large (p := name (widths E) p) d.slide (preserves p (size p) s h) (widths E)
  rw [same_branches]
  exact t

/-- Labelled padding for a composite with no horizontal cut. The same
    substitution supplies the nullhomotopy and the rank inequality. -/
theorem padding_lemma (h : Seamless (readDisk p)) (t : 2 ≤ number (widths E) (readDisk p)) :
    ∃ s : Ends p,
      (∃ j, Pasting.Homotopic (Bar.induced (Term.change (substitution p (size p) s).nerve
        (name (widths E) p))) (Bar.induced (Bar.fix (Term.presentations (name (widths E) p)) j))) ∧
      Seamless (readDisk (result p (size p) s)) ∧
      ¬ (letters₂ (Adjoin (Tagged G))).generated (result p (size p) s) ∧
      ∀ ⦃q⦄, Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q (result p (size p) s) →
        order (rank (widths E) (readDisk q)) (rank (widths E) (readDisk p)) := by
  obtain ⟨s,_,r,u,v⟩ := descend p (size p) h t
  exact ⟨s,contracts p s h t,r,u,v⟩

end Ribbon.Construction

theorem Comparison.contracts_padding (E : (objects O).Ends → Type) : Comparison.ContractsPadding E := by
  intro G p h k
  obtain ⟨s,u,_⟩ := Construction.padding_lemma p h k
  exact ⟨Construction.size p,s,u⟩

end
end WeakUnits.Cells.Plane
