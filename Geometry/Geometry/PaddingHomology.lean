module
public import Geometry.SingularVanishing
public import Geometry.TopologicalPadding

@[expose] public section

/-! # A single padding kills all positive homology groups while decreasing the factor grading -/

namespace WeakUnits.Geometry.IntegralChains
open CategoryTheory Limits
open scoped Simplicial
open Pasting Pasting.Integral
noncomputable section
universe u v
variable {A B : Type} {M : Type*} [AddCommGroup M]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : Pasting.Simp} {m n : ℕ} (R : C)

variable [CategoryWithHomology C]
open HomologicalComplex

open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Theta.Positive Theta.Positive.PureSite
open Cells.Plane Cells.Plane.Band Cells.Plane.Panel
open Wiring.Address Ribbon PathCode Ribbon.Adjoin Paths.Arms
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {p : Alphabet.Word (two G)}

theorem kills (a : Selection p) (h : Panel.diagram (widths E) p)
    (b : 2 ≤ number (widths E) (readDisk p)) (n : ℕ) (pos : 0 < n) :
    SSet.homologyMap (arrow (expandArrow a)) R n = 0 ∧
    (singular R n).map (realize (expandArrow a)) = 0 ∧
    (singular R n).map (TopCat.ofHom (betweenStrings a h)) = 0 := by
  obtain ⟨_,e⟩ := a.contract ((Ports.connected_iff _ _).mp h) b
  have w := expand_null a h b
  exact ⟨contracted R e n pos, singular_zero R w n pos,
    singular_zero R ((w.comp_left _).comp_right _) n pos⟩

/-- The chosen substitution is independent of the homological degree. -/
theorem all_degrees (h : Panel.diagram (widths E) p)
    (b : 2 ≤ number (widths E) (readDisk p)) :
    ∃ a : Selection p,
      (∀ n, 0 < n → SSet.homologyMap (arrow (expandArrow a)) R n = 0 ∧
        (singular R n).map (realize (expandArrow a)) = 0 ∧
        (singular R n).map (TopCat.ofHom (betweenStrings a h)) = 0) ∧
      a.pivot.M = area (readDisk p) + 2 ∧
      number (widths E) (readDisk a.expanded) = number (widths E) (readDisk p) ∧
      exterior (widths E) (readDisk a.expanded) = exterior (widths E) (readDisk p) ∧
      ∀ ⦃q⦄, Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q a.expanded →
        Paths.order (grade (widths E) (readDisk q)) (grade (widths E) (readDisk p)) := by
  obtain ⟨a,_,_,_,m,t⟩ := lemma_10_3 h b
  exact ⟨a,kills R a h b,m,t⟩

end
end WeakUnits.Geometry.IntegralChains
