module
public import Geometry.PureFamilyImage
public import Geometry.SpanClassTheorem

@[expose] public section

/-! # Simultaneous strict comparison over a coherent essential image -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families.Universal
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source Parts StrictAction Sides)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Cells Cells.Native Cells.Native.Levels
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

open Categories (Base)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {K : SSet.{1}} {i : WeakUnits.Geometry.Localization.original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
open PureAmbient.Families
open Prescribed.Universal (IsComparison comparison_iff)
variable {B : Fin 2 → J ⥤ Base cellSource}
    {L : SSet.{1}} {j : WeakUnits.Geometry.Localization.original (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L}
/-- An arbitrary fibrant target presented by a coherent diagram
of complete models after localization. -/
theorem span_over_image (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (h : PositiveFibrant T) (d : InImage j T)
    (a : ∀ k, ArrowAt j (cellNerve (B k)) T)
    (c : ∀ k, TestsAt m n (unpack (B k)) (a k)) :
    StrictSpan B ∧
    (∃ p : ∀ k, cellNerve (B k) ⟶ T, ∀ k, ClassOf (a k) (p k)) ∧
    ∀ p : ∀ k, cellNerve (B k) ⟶ T, (∀ k, ClassOf (a k) (p k)) →
      OnFree (T := T) (paired (fun k => unpack (B k)) p) :=
  span_of_classes m n h (objectwise m n d) a c

def replaced (j : WeakUnits.Geometry.Localization.original
    (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L) (D : J ⥤ ThetaModels)
    {R : J ⥤ Pure} (a : ArrowAt j R (D ⋙ toPure)) :
    ArrowAt j R (commonTarget D) :=
  a ≫ (chosenHo j).map (X := atObj (D ⋙ toPure)) (Y := atObj (commonTarget D)) (commonUnit D)

/-- Starting with localized arrows into the unmodified restriction,
one replacement suffices for both natural comparisons. -/
theorem from_restriction (m : IsLocalization (marked _) i)
    (n : IsLocalization (marked _) j) (D : J ⥤ ThetaModels)
    (a : ∀ k, ArrowAt j (cellNerve (B k)) (D ⋙ toPure))
    (c : ∀ k, TestsAt m n (unpack (B k)) (replaced j D (a k))) :
    StrictSpan B ∧ ∃ p : ∀ k, cellNerve (B k) ⟶ commonTarget D,
      (∀ k, ClassOf (replaced j D (a k)) (p k)) ∧
      OnFree (T := commonTarget D) (paired (fun k => unpack (B k)) p) := by
  obtain ⟨s,⟨p,e⟩,w⟩ := span_over_image (B := B) m n (target_injective D)
    (common_image n D) (fun k => replaced j D (a k)) c
  exact ⟨s,p,e,w p e⟩

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
