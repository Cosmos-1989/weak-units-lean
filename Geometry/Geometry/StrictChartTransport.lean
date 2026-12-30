module
public import Geometry.ProperChartTransport
public import Geometry.StrictComputadCharts
public import Geometry.CartesianTower
public import WeakUnits.StrictDecompositionLifting

@[expose] public section

/-! # Strict charts and proper charts under generator-preserving functors -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open StrictTower.Globes.Internal.Computad (Preserves)
open StrictTower.Computad (Three)
open Unital (StrictCat)
noncomputable section
variable {P Q : Globes.Internal.Computad} {F : Three.Hom P.T Q.T}
    (h : Preserves P Q F) (r : P.Arrow)
def change : IsoCat (All P r) (All Q (Three.mul r F)) :=
  ((coordinate P r).trans (Labelled.reindex h.on_shapes _ (P.rigid r))).trans
    (coordinate Q (Three.mul r F)).symm

def changeProper : IsoCat (Proper P r) (Proper Q (Three.mul r F)) :=
  ((properCoordinate P r).trans (Labelled.reindexProper h.on_shapes _ (P.rigid r))).trans
    (properCoordinate Q (Three.mul r F)).symm

theorem on_labels (p : All P r) :
    ((change h r).functor.obj p).label = Three.mul p.label F := rfl

theorem on_arrows {p q : All P r} (u : p ⟶ q) :
    ((change h r).functor.map u).val = u.val :=
  (description 3).on_decode u.val

theorem on_arrows_back {p q : All Q (Three.mul r F)} (u : p ⟶ q) :
    ((change h r).inverse.map u).val = u.val :=
  (description 3).on_decode u.val

abbrev inclusion (P : Globes.Internal.Computad) (r : P.Arrow) : Proper P r ⥤ All P r :=
  (StrictChart.proper (description 3) r).ι

theorem proper_natural :
    (changeProper h r).functor ⋙ inclusion Q (Three.mul r F) =
      inclusion P r ⋙ (change h r).functor := rfl

theorem proper_inverse :
    (changeProper h r).inverse ⋙ inclusion P r =
      inclusion Q (Three.mul r F) ⋙ (change h r).inverse := rfl

end
end WeakUnits.Geometry.Subdivision.StrictComputad
