module
public import WeakUnits.SuccessiveOrdinaryCategory

@[expose] public section

/-! # Action of each prescribed hom map on the ordinary truncations -/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Products (binary first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same Inverse together)
open Pasting (HEquiv)
noncomputable section
variable {n : Nat} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {X Y Z : Model n}
variable {A B C : Category n} (F : Functor A B) {x y z : A.O}
def map (M : Assigned P) (F : Functor A B) {x y : A.O} (p : Class P (A.hom x y)) :
    Class P (B.hom (F.obj x) (F.obj y)) :=
  ((entry M (F.arr x y)).val (theta n).pt).components p

include h in
theorem natural (p : Actions.Class (A.hom x y)) :
    change P _ (Actions.map F p) = map M F (change P _ p) := by
  refine Quotient.inductionOn p fun v => ?_
  exact (Rect.Direct.component
    (p := (F.arr x y).send.thenMap (P (B.hom (F.obj x) (F.obj y))).compare)
    (q := (P (A.hom x y)).compare.thenMap (entry M (F.arr x y)))
    (square h (F.arr x y)) (theta n).pt).vertices v

include h in
theorem map_rep (p : Vertex (A.hom x y)) :
    map M F (rep P p) = rep P (app (F.arr x y) p) :=
  (natural h F (Actions.rep p)).symm.trans
    (congrArg (change P _) (Actions.map_rep F p))

include h in
theorem map_unit (x : A.O) :
    map M F (rep P (A.units x).choose) = rep P (B.units (F.obj x)).choose :=
  (natural h F (Actions.identity A x)).symm.trans
    (congrArg (change P _) (Actions.map_identity F x))

theorem map_mult (p : Class P (A.hom x y)) (q : Class P (A.hom y z)) :
    map M F (mult h A.op p q) = mult h B.op (map M F p) (map M F q) := by
  obtain ⟨a,rfl⟩ := onto P _ p
  obtain ⟨b,rfl⟩ := onto P _ q
  rw [mult_rep,map_rep h,map_rep h,map_rep h,mult_rep,Reconstruction.on_products]

def onCategory : Ordinary.Fun (truncation h A) (truncation h B) where
  obj := F.obj
  map := map M F
  one := map_unit h F
  mul := map_mult h F

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
