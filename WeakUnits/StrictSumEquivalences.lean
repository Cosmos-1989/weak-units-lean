module
public import WeakUnits.StrictSourceSums
public import WeakUnits.IndexedCoproducts

@[expose] public section

/-! # Disjoint unions of Dwyer–Kan equivalences -/
namespace WeakUnits.Cells.Native.Union.Real
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Recognition (LabelSquare Covers)
open Pasting (Partition)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open WeakUnits.Cells.Native.Globular (Model)
noncomputable section
variable {I : Type} {n : Nat}
variable (F : I → Model n)
open WeakUnits.Cells.Native.Globular (Arrow)
open Tower.Tensor (original)
variable {Y : Model n} (u : ∀ i, Arrow (F i) Y)

open Pasting (HEquiv)
variable {G : I → Model n}

theorem weak (v : ∀ i, Arrow (F i) (G i)) (e : ∀ i, (v i).read.DK) :
    (onArrows F v).read.DK := by
  apply (Arrow.criterion _).mp
  intro t
  apply HEquiv.cancel_left (pointwise F t)
  change HEquiv (((comparison F).thenMap (onArrows F v).send).val t)
  rw [natural]
  have x := Pasting.Families.add_equiv (E := fun i => (part F i).obj t)
    (F := fun i => (part G i).obj t) (f := fun i => ((v i).send.val t))
    (fun i => (Arrow.criterion (v i)).mpr (e i) t)
    (fun i => Theta.Site.object_kan ((terms F i).complete _).fibrant.injective t)
    (fun i => Theta.Site.object_kan ((terms G i).complete _).fibrant.injective t)
  exact x.comp (pointwise G t)

end
end WeakUnits.Cells.Native.Union.Real
