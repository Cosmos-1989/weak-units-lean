module
public import WeakUnits.EnrichedAssemblyUnit
public import WeakUnits.GlobalComparison
public import WeakUnits.DiagramLocalizations

@[expose] public section

/-! # Simultaneous localization of the two presentations and all their relative diagram categories -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
open Extraction (onMap revertMap on_revert revert_on)
variable {A B C D : Category n} {M : Model n} {t : (theta n).Obj}
open Ordinary (RelFun Change LocalizedInverses)
open Rezk.Kan
open CellModel (recursive_laws)
open Theta.Direct.Grid (Global)
open Extraction (functor)

theorem global (n : Nat) : Global (functor n) (reverse n) where
  detects p := (Extraction.dk p).symm
  reflects := detects
  unit := .step (source n)
  counit := .step (target n)

theorem localized (n : Nat) : LocalizedInverses (functor n) (reverse n) :=
  (global n).diagrams.localize_both (recursive_laws (n+1)) (laws n)
    (Globular.identities (n+1)) (identities n)

theorem localized_diagrams (n : Nat) (I : Ordinary.Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (functor n)) (Ordinary.Diagrams.post I (reverse n)) :=
  Ordinary.Diagrams.localized I (global n).diagrams (recursive_laws (n+1)) (laws n)
    (Globular.identities (n+1)) (identities n)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
