module
public import Geometry.PlanarPresentations
public import WeakUnits.AllArmsPadding

@[expose] public section

/-! # Topological nullhomotopy and the all-arms bound for a single substitution -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells.Plane

open Cells.Plane.Band Cells.Plane.Panel
open Wiring.Address Ribbon PathCode Ribbon.Adjoin Paths.Arms
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {p : Alphabet.Word (two G)}

abbrev expandArrow (a : Selection p) :=
  Bar.induced (Term.change a.subst.nerve (name (widths E) p))

theorem expand_null (a : Selection p) (h : Panel.diagram (widths E) p)
    (b : 2 ≤ number (widths E) (readDisk p)) :
    (realize (expandArrow a)).hom.Nullhomotopic := by
  obtain ⟨_,e⟩ := a.contract ((Ports.connected_iff _ _).mp h) b
  exact null_fixed e

abbrev verticalSpace (p : Alphabet.Word (two G)) :=
  space (Bar.nerve (Division.category (readDisk p)))

theorem connected_after (a : Selection p) (h : Panel.diagram (widths E) p) :
    Panel.diagram (widths E) a.expanded :=
  (Ports.connected_iff _ _).mpr (a.connected ((Ports.connected_iff _ _).mp h))

def betweenStrings (a : Selection p) (h : Panel.diagram (widths E) p) :
    C(verticalSpace p,verticalSpace a.expanded) :=
  (realize (asVertical (connected_after a h)).to).hom.comp
    ((realize (expandArrow a)).hom.comp
      ((realize (names h).to).hom.comp (realize (asVertical h).inv).hom))

/-- The vertical map is obtained by conjugating the actual map of
labelled presentations by the naming and vertical homeomorphisms. -/
theorem lemma_10_3 (h : Panel.diagram (widths E) p) (b : 2 ≤ number (widths E) (readDisk p)) :
    ∃ a : Selection p,
      (realize (expandArrow a)).hom.Nullhomotopic ∧
      (betweenStrings a h).Nullhomotopic ∧
      (∀ x (g : FundamentalGroup (verticalSpace p) x),
        FundamentalGroup.map (betweenStrings a h) x g = 1) ∧
      a.pivot.M = area (readDisk p) + 2 ∧
      number (widths E) (readDisk a.expanded) = number (widths E) (readDisk p) ∧
      exterior (widths E) (readDisk a.expanded) = exterior (widths E) (readDisk p) ∧
      ∀ ⦃q⦄, Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q a.expanded →
        Paths.order (grade (widths E) (readDisk q)) (grade (widths E) (readDisk p)) := by
  have v := (Ports.connected_iff _ _).mp h
  obtain ⟨a⟩ := select v b
  have e := expand_null a h b
  have w : (betweenStrings a h).Nullhomotopic :=
    (e.comp_left _).comp_right _
  exact ⟨a,e,w,fun _ g => Loops.null w g,a.amount,a.count,a.preserved,fun _ => a.smaller v b⟩

end
end WeakUnits.Geometry
