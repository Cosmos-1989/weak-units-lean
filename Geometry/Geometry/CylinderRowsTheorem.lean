module
public import Geometry.RowPresentation
public import WeakUnits.FiniteTowerRecursion

@[expose] public section

/-! # The natural row comparison for the prescribed recursive nerve, in every finite dimension -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Rows
open Rect.Prolong.Tables
open Family (completedAt)
variable {m l k : ℕ} (F : J → PositiveDiagram n) {q : I → I → J}
  (D : MarkedTable (Family.tags F) q)
open Theta.Strings Theta.Collapse.Wreath Cells Cells.Native
open Cells.Native.Labels.Arrays (pairAt pack Content)
namespace TowerRows
variable {B : Type} {d w : ℕ} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w A.next n} (r : Tower.Recursive (Tower.step h A U)) (a : B)

abbrev fibres (U : Tower w A.next n) (e : A.Ends) : PositiveDiagram n :=
  ⟨U.nerve e,U.marks e⟩

abbrev nerveTable : MarkedTable (Family.tags (fibres U)) (pairAt A a) :=
  Labels.Arrays.table h (r.admits.closed a)

theorem rows : Presentation (fibres U) (nerveTable r a) :=
  presentation _ _ r.tail.products

/-- This is an isomorphism of positive outer diagrams, evaluated in
any category that inverts the pointwise weak equivalences. -/
def localized {E : Type*} [Category* E] {L : Full (theta n) ⥤ E}
    (v : (pointwise _).IsInvertedBy L) :
    (source (fibres U) (nerveTable r a) ⋙ realization n) ⋙ L ≅
      Total.diagram (nerveTable r a).table ⋙ L :=
  (rows r a).iso _ _ v

/-- The image of a string agrees in every simplicial degree with the
canonical label in the recursive construction. -/
theorem native_label (z : Names (A.X a) m) (t : (theta n).Obj) (p : Content U.system z t)
    (b : ℕ) :
    ((Family.coproductLabel (terms (fibres U) (pairAt A a) m) |>.seq
      (Positive.arrow (site n) (readMap (normalizeRow (fibres U) (nerveTable r a) m)))).val t).app
        (m := b) ⟨z,p⟩ =
      Labels.Arrays.label h (r.admits.closed a) (pack z p) b :=
  by
    erw [on_row (fibres U) (nerveTable r a) m]
    rfl

end TowerRows

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
