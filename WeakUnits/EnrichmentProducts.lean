module
public import WeakUnits.EnrichmentCoordinates

@[expose] public section

/-! # Pairing in the strict category evaluates to the marked pair of labels -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
theorem app_pair (f : Arrow M X) (g : Arrow M Y) (x : At M t) :
    app (pair f g) x = join (app f x) (app g x) := by
  have e := Globular.Products.projections f g
  refine (eta (app (pair f g) x)).symm.trans ?_
  rw [← app_comp,← app_comp,e.1,e.2]

def pull (g : (theta n).hom t u) (k : (site n).has g) (x : At X u) : At X t :=
  (X.val.system.pull g k).val PUnit.unit x

theorem app_natural (f : Arrow X Y) (g : (theta n).hom t u) (k : (site n).has g)
    (x : At X u) : pull g k (app f x) = app f (pull g k x) :=
  (f.read.onNerve.natural g k x).symm

theorem join_natural (g : (theta n).hom t u) (k : (site n).has g)
    (x : At X u) (y : At Y u) : pull g k (join x y) = join (pull g k x) (pull g k y) := by
  refine (eta (pull g k (join x y))).symm.trans ?_
  rw [← app_natural,← app_natural,fst,snd]

variable {i : Fin n}
open Disks (globes)

theorem app_marked (f : Arrow X Y) (x : At X ((globes n).upper i))
    (e : (Decoding.weakUnits X).has i x) : (Decoding.weakUnits Y).has i (app f x) :=
  (Decoding.marked f).keep i x e

theorem join_marked (x : At X ((globes n).upper i)) (y : At Y ((globes n).upper i))
    (e : (Decoding.weakUnits X).has i x) (d : (Decoding.weakUnits Y).has i y) :
    (Decoding.weakUnits (binary X Y)).has i (join x y) :=
  (ModelFor.binaryNerve X Y).decode.keep i (x,y) ⟨e,d⟩

end
end WeakUnits.Cells.Native.Enrichment
