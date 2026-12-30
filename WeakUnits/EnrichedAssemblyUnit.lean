module
public import WeakUnits.EnrichedWeakLaws

@[expose] public section

/-! # The source comparison is a strict natural isomorphism, objectwise Dwyer–Kan -/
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
variable {X Y : Model (n+1)}

def into (X : Model (n+1)) : Arrow X (built (enriched X)) :=
  revertMap (X := X) (Y := built (enriched X)) (fromInput (enriched X))

def out (X : Model (n+1)) : Arrow (built (enriched X)) X :=
  revertMap (X := built (enriched X)) (Y := X) (toInput (enriched X))

theorem image_into (X : Model (n+1)) : onMap (into X) = fromInput (enriched X) :=
  on_revert (X := X) (Y := built (enriched X)) _

theorem image_out (X : Model (n+1)) : onMap (out X) = toInput (enriched X) :=
  on_revert (X := built (enriched X)) (Y := X) _

theorem into_out (X : Model (n+1)) : (into X).seq (out X) = Globular.Arrow.id X := by
  apply faithful
  rw [Extraction.composition,image_into,image_out,from_to,Extraction.identity]

theorem out_into (X : Model (n+1)) : (out X).seq (into X) = Globular.Arrow.id _ := by
  apply faithful
  rw [Extraction.composition,image_out,image_into,to_from,Extraction.identity]

theorem source_natural (p : Arrow X Y) :
    p.seq (into Y) = (into X).seq (onFunctor (onMap p)) := by
  apply faithful
  rw [Extraction.composition,Extraction.composition,image_into,image_into,square]
  exact target_natural (onMap p)

def source (n : Nat) : Change (.identity (Globular.source (n+1)))
    ((Extraction.functor n).follow (reverse n)) where
  val := into
  weak X := dk_iso (into X) (out X) (into_out X) (out_into X)
  natural := source_natural

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
