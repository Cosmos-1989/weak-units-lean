module
public import Geometry.ComponentsDetectIsomorphisms
public import WeakUnits.LocalizationLabels
public import WeakUnits.LayeredExtension

@[expose] public section

/-! # Marked labellings computed from the localization of strict models -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post


open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀ mapπ₀)
open Large (raiseComponents)

namespace StrictLabels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Enriched (asSpace)
open Enriched.Labels (valid positive pureSite rectangles)
open SegalFibre (Detected detect)
variable (A B : Globular.Model 4)

abbrev arrows := MG.maps (identities (Globular.source 4)) A B
abbrev realized := asSpace ((A.val.real .unit).maps (B.val.real .unit))

def toRealized : Tamsamani.Hom (arrows A B) (realized A B) :=
  (topTheta 4).pullToModels (Sites.realize 4) A B

theorem realized_equivalence : Invertible (toRealized A B) :=
  (MG.mapping_equivalence (identities (Globular.source 4)) (Sites.identities _)
    Sites.theorem_1_2.diagrams.localized.higher.infinity A B).comp
      ((topTheta 4).returnEquivalence ((Sites.realize 4).obj A) ((Sites.realize 4).obj B))

abbrev marks := A.val.marks .unit
abbrev target := B.val.real .unit

def toValid := valid (marks A) (target B) (toRealized A B)
def toPositive := positive (marks A) (target B) (toRealized A B)
def toPure := pureSite (marks A) (target B) (toRealized A B)
def toRect := rectangles (marks A) (target B) (toRealized A B)

theorem comparisons :
    Invertible (toValid A B) ∧ Invertible (toPositive A B) ∧
      Invertible (toPure A B) ∧ Invertible (toRect A B) :=
  Enriched.Labels.comparison _ _ _ (B.val.complete .unit) (realized_equivalence A B)

theorem factorization :
    (toPure A B).comp (Basis.asHom (PureSite.markedRows (marks A) (target B))) =
      toRect A B :=
  Enriched.Labels.through_pure _ _ _

def liftMap {S : Tamsamani.Space.{0} 0} (f : Tamsamani.Hom (arrows A B) S) :
    HomSpace (C := Globular.source 4) A B ⟶ Large.lifted S :=
  Large.induced (f.comp (TupleFrame.enter S))

theorem detected {S : Tamsamani.Space.{0} 0} (f : Tamsamani.Hom (arrows A B) S)
    (e : Invertible f) : Detected (liftMap A B f) :=
  detect (e.comp (Basis.up_invertible S))

theorem all_sites :
    Detected (liftMap A B (toValid A B)) ∧ Detected (liftMap A B (toPositive A B)) ∧
    Detected (liftMap A B (toPure A B)) ∧ Detected (liftMap A B (toRect A B)) := by
  obtain ⟨a,b,c,d⟩ := comparisons A B
  exact ⟨detected A B _ a,detected A B _ b,detected A B _ c,detected A B _ d⟩

end StrictLabels
end
end WeakUnits.Geometry.Localization
