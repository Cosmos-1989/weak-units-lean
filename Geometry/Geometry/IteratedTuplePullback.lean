module
public import Geometry.IteratedEndpointMaps

@[expose] public section

/-! # Every tuple fibre is a pullback inside the actual preceding category -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
open Ends (piece includePiece erase)
variable (X : L.Stage) (m : ℕ) (t : Fin (m+1) → L.ordinary X)

abbrev fibreModel := piece (L.inside X) (m := m) fun i => (t i).val

def fibre : L.Obj := L.view.strictInv.obj (L.fibreModel X m t)

def entry : L.fibre X m t ⟶ X.obj.obj (op ⦋m⦌) :=
  L.view.strictInv.map (includePiece (L.inside X) (m := m) (fun i => (t i).val)) ≫
    (L.atDegree X m).hom

def exit : L.fibre X m t ⟶ L.one :=
  L.view.strictInv.map (erase (L.fibreModel X m t))

theorem tuple_pullback :
    IsPullback (L.entry X m t) (L.exit X m t) (L.endpoints X m) (L.named X m t) := by
  have w := (Ends.pullback (L.inside X) (m := m) (fun i => (t i).val)).map L.view.strictInv
  exact w.of_iso (Iso.refl _) (L.atDegree X m) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem cancelling {T : L.Obj} {f g : T ⟶ L.fibre X m t}
    (h : f ≫ L.entry X m t = g ≫ L.entry X m t) : f = g :=
  (L.tuple_pullback X m t).hom_ext h (L.terminal.hom_ext _ _)

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
