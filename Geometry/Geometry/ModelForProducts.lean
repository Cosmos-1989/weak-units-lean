module
public import Geometry.RecursiveHomEquivalences
public import WeakUnits.RowModelProjections

@[expose] public section

/-! # Products of strict models with prescribed marked hom diagrams -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Disks (globes)
noncomputable section
variable {n : ℕ} {I : Type} {E : I → Space (site n)} {D : ∀ i, Marking (globes n) (E i)}
    (X : ModelFor (Assembly.productMarks D)) (Y : ∀ i, ModelFor (D i))
abbrev object {P : Space (site n)} {A : Marking (globes n) P} (Z : ModelFor A) : Source n :=
  ⟨Z.obj⟩

def fan : Fan (fun i => object (Y i)) :=
  Fan.mk (object X) (fun i => ModelFor.project X Y i)

def universal : IsLimit (fan X Y) :=
  Fan.IsLimit.mk _ (fun s => ModelFor.collect X Y s.proj)
    (fun s => ModelFor.collect_project X Y s.proj)
    (fun s _ h => ModelFor.joint X Y _ _
      (fun i => (h i).trans (ModelFor.collect_project X Y s.proj i).symm))

variable {P Q : Space (site n)} {M : Marking (globes n) P} {N : Marking (globes n) Q}
    (U : ModelFor M) (V : ModelFor N)
def marked : GlobularCylinder.diagram U.obj ≅ (⟨P,M⟩ : MarkedCompletion.PositiveDiagram n) where
  hom := U.encode
  inv := U.decode
  hom_inv_id := U.left
  inv_hom_id := U.right

theorem commute (p : Marking.Hom M N) :
    (GlobularCylinder.nerve n).map (X := object U) (Y := object V) (U.map V p) ≫
      (marked V).hom = (marked U).hom ≫ p :=
  U.map_square V p

end
end WeakUnits.Geometry.GlobularRows
