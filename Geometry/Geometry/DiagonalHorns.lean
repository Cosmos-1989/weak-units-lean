module
public import Geometry.DiagonalLifting
public import Geometry.HorizontalHorns

@[expose] public section

/-! # From inner fibrations of simplicial sets to relative spine lifts -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{0} 1} {X Y Z : SSet.{1}} {p : X ⟶ Y}
open Rezk.Kan.CSS (row spine walking origin)
open Rezk.Kan.MG.Inner (horn)

open Bisimplicial.Underlying (in_horn)
open SSet (InnerFibration)
variable {i : Fin (n+1)}

def simplexIso (n : ℕ) : diag (row n) ≅ Δ[n] where
  hom := {
    app _ := ↾fun x => encode x.down
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl }
  inv := {
    app _ := ↾fun x => ⟨decode x⟩
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact Large.encode_decode _

def hornIso (i : Fin (n+1)) : diag (horn i).obj ≅ (Λ[n,i] : SSet.{1}) where
  hom := {
    app _ := ↾fun x => ⟨encode x.down.val,(in_horn _ _).mpr x.down.property⟩
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl }
  inv := {
    app _ := ↾fun x => ⟨⟨decode x.val,(in_horn _ _).mp x.property⟩⟩
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Large.encode_decode x.val)

theorem horn_square (i : Fin (n+1)) :
    Λ[n,i].ι ≫ (simplexIso n).inv = (hornIso i).inv ≫ onDiag (incl (horn i)) := rfl

theorem diagonal_inner [InnerFibration p] {i : Fin (n+2)}
    (l : 0 < i.val) (r : i.val < n+1) :
    HasLiftingProperty (onDiag (incl (horn i))) p := by
  let _ : HasLiftingProperty Λ[n+1,i].ι p :=
    Joyal.lift_iff.mp (Joyal.inner_lifts l r)
  constructor
  intro f g sq
  have t : CommSq ((hornIso i).inv ≫ f) Λ[n+1,i].ι p ((simplexIso _).inv ≫ g) :=
    ⟨by rw [Category.assoc,sq.w,← Category.assoc,← horn_square,Category.assoc]⟩
  have e : onDiag (incl (horn i)) ≫ (simplexIso _).hom = (hornIso i).hom ≫ Λ[n+1,i].ι := rfl
  exact ⟨⟨(simplexIso _).hom ≫ t.lift,by rw [← Category.assoc,e,Category.assoc,t.fac_left,
    Iso.hom_inv_id_assoc],by rw [Category.assoc,t.fac_right,Iso.hom_inv_id_assoc]⟩⟩

theorem map_inner [InnerFibration p] : MG.Inner.InnerLifts (map p) := by
  intro n i l r
  cases n with
  | zero => omega
  | succ k => exact lift_from_diag _ (thin_row _) (diagonal_inner l r)

theorem spine_llp (n : ℕ) (p : X ⟶ Y) [InnerFibration p] :
    HasLiftingProperty (onDiag (incl (spine n))) p :=
  lift_diag _ (thin_row _) (MG.Inner.spine_lift map_inner n)

end
end WeakUnits.Geometry.Rectangular
