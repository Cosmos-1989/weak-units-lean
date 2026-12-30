module
public import Geometry.OuterModelRealization

@[expose] public section

/-! # The recursive realization formula on the actual strict rows of a globular tower -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Sites.MarkedCompletion.Rows (OuterIndex)
open Rect.Prolong.Tables (Names MarkedTable entry)
open ModelFor.Rows (row piece face)
noncomputable section
open MarkedCompletion.Rows.TowerRows (fibres nerveTable)
open ModelFor.Rows (lower)
variable {n d v : ℕ} {B : Type} {S : Cells.Signature B d v} {A : Cells.Layer S}
    {h : d < v} {V : Tower v A.next n} (r : (Tower.step h A V).Recursive)
    (b : d+1+n ≤ v) (a : B)
def strictRows : OuterIndexᵒᵖ ⥤ Source n :=
  levels (fibres V) (nerveTable r a) (lower r b)

def markedRows : strictRows r b a ⋙ GlobularCylinder.nerve n ≅
    MarkedCompletion.Rows.source (fibres V) (nerveTable r a) :=
  nerveLevels _ _ _

theorem segal : Rect.Prolong.Segal (nerveTable r a).table.rows :=
  (MarkedCompletion.Rows.TowerRows.rows r a).segal

variable {E : Type*} [Category* E] {L : Full (theta n) ⥤ E}

def rowComparison (w : (pointwise _).IsInvertedBy L) :
    (strictRows r b a ⋙ (GlobularCylinder.nerve n ⋙ MarkedCompletion.realization n)) ⋙ L ≅
      MarkedCompletion.Rows.Total.diagram (nerveTable r a).table ⋙ L :=
  localized (fibres V) (nerveTable r a) (lower r b) r.tail.products w

def rowPrescribed (w : (pointwise _).IsInvertedBy L) :
    (strictRows r b a ⋙ (GlobularCylinder.nerve n ⋙ prescribedFunctor n)) ⋙ L ≅
      MarkedCompletion.Rows.Total.diagram (nerveTable r a).table ⋙ L :=
  localizedPrescribed (fibres V) (nerveTable r a) (lower r b) r.tail.products w

end
end WeakUnits.Geometry.GlobularRows
