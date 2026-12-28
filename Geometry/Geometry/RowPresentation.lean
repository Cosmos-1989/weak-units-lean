module
public import Geometry.RowLabelComparison

@[expose] public section

/-! # Simultaneous row comparison before and after inverting pointwise equivalences -/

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

universe u v

structure Presentation : Prop where
  comparisons : ∀ m, Comparison F (indices q m)
  complete : ∀ m, Complete ((Total.diagram D.table).obj m)
  first_map : ∀ m, pointwise _ ((comparison F D).app m)
  second_map : ∀ m, pointwise _ ((toTable F D).app m)
  labels : ∀ m, succeeds (Family.union (terms F q m)).marking (rowLabel F q m)
  segal : Rect.Prolong.Segal D.table.rows

theorem presentation (h : ProductCompatible (Family.tags F)) : Presentation F D :=
  ⟨fun m => compare F (indices q m) h,fun m => normalized_complete F D m.unop.val,
    comparison_weak F D,toTable_weak F D h,row_presents F D h,D.segal h⟩

variable {E : Type u} [Category.{v} E] {L : Full (theta n) ⥤ E}

def invertMap {P Q : OuterIndexᵒᵖ ⥤ Full (theta n)}
    (w : (pointwise _).IsInvertedBy L) (a : P ⟶ Q) (k : ∀ m, pointwise _ (a.app m)) :
    P ⋙ L ≅ Q ⋙ L :=
  NatIso.ofComponents (F := P ⋙ L) (G := Q ⋙ L) (fun m => by
    letI := w _ (k m)
    exact asIso (L.map (a.app m))) fun {x y} f => by
      change L.map (P.map f) ≫ L.map (a.app y) = L.map (a.app x) ≫ L.map (Q.map f)
      rw [← L.map_comp,← L.map_comp,a.naturality]

def Presentation.iso (p : Presentation F D) (w : (pointwise _).IsInvertedBy L) :
    (source F D ⋙ realization n) ⋙ L ≅ Total.diagram D.table ⋙ L :=
  (invertMap w (comparison F D) p.first_map).symm ≪≫ invertMap w (toTable F D) p.second_map

theorem Presentation.factor (p : Presentation F D) (w : (pointwise _).IsInvertedBy L)
    (m : OuterIndexᵒᵖ) :
    L.map ((comparison F D).app m) ≫ (p.iso F D w).hom.app m =
      L.map ((toTable F D).app m) :=
  ((invertMap w (comparison F D) p.first_map).app m).hom_inv_id_assoc (L.map ((toTable F D).app m))

end Rows

end
end WeakUnits.Geometry.Sites.MarkedCompletion
