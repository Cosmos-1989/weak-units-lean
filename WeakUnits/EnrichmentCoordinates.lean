module
public import WeakUnits.StrictSourceProducts
public import WeakUnits.RowModelBinary

@[expose] public section

/-! # Calculus of generalized elements in products of marked positive nerves -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
abbrev At (X : Model n) (t : (theta n).Obj) := (X.val.system.atShape t).X PUnit.unit
def app (f : Arrow X Y) (u : At X t) : At Y t := (f.read.onNerve.atShape t).val PUnit.unit u

theorem app_comp (f : Arrow X Y) (g : Arrow Y Z) (u : At X t) :
    app (f.seq g) u = app g (app f u) := by
  unfold app
  rw [Globular.Arrow.read_seq]
  exact Tower.Strict.app_seq f.read g.read t PUnit.unit u

theorem app_id (u : At X t) : app (Globular.Arrow.id X) u = u := by
  unfold app
  rw [Globular.Arrow.read_id]
  exact Tower.Strict.app_id X.val t _ u

def join (x : At X t) (y : At Y t) : At (binary X Y) t :=
  merge (base n) (base n) X.val Y.val t PUnit.unit x y

theorem projections (z : At (binary X Y) t) :
    (app (first X Y) z,app (second X Y) z) =
      project (base n) (base n) X.val Y.val t PUnit.unit z := by
  unfold app first second
  erw [Globular.Arrow.read_pack,Globular.Arrow.read_pack]
  rfl

theorem fst (x : At X t) (y : At Y t) : app (first X Y) (join x y) = x :=
  congrArg Prod.fst ((projections (join x y)).trans
    (project_merge (base n) (base n) X.val Y.val t _ x y))

theorem snd (x : At X t) (y : At Y t) : app (second X Y) (join x y) = y :=
  congrArg Prod.snd ((projections (join x y)).trans
    (project_merge (base n) (base n) X.val Y.val t _ x y))

theorem eta (z : At (binary X Y) t) :
    join (app (first X Y) z) (app (second X Y) z) = z :=
  (congrArg (fun p : At X t × At Y t => join p.1 p.2) (projections z)).trans
    (merge_project (base n) (base n) X.val Y.val t PUnit.unit z)

end
end WeakUnits.Cells.Native.Enrichment
