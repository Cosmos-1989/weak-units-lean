module
public import Geometry.PresentationCriterion

@[expose] public section

/-! # Recovery of a complete Segal space from its horizontal quasicategory -/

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

open Rezk.Kan.Embedding (diagonal along front includeRow place sample takeRow flatten sheet spread)
open Bisimplicial.Ho (horizontal horizontalMap)
open SimplicialHo (interval atBit Related Inverses Categorical Pair)
variable {A B C : Space.{1} 1} {X Y Z : SSet.{1}} {K L : Space.{1} 0}

open Ordinary (Relative)
open Joyal.Marked (Inverts ExtensionTest IsLocalization)
open MG (Presents ordinary marks InvertsMarks)
variable {D : Relative.{1,0}} {i : Hom (ordinary D) A}

open Bisimplicial.Underlying (underlying)

theorem tested_row (a : Hom A (nerve X)) :
    tested a = horizontalMap a ≫ (rowIso X).hom := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  exact grid_value a x (Delta.ident n.unop.len) (Delta.drop n.unop.len)

/-- The comparison is fixed on the horizontal row. -/
theorem recovery (a : CSS.Complete A) :
    ∃ f : Hom A (nerve (horizontal A)), Invertible f ∧ horizontalMap f = (rowIso _).inv := by
  let _ := underlying a
  obtain ⟨f,h⟩ := tested_onto a.fibrant (𝟙 (horizontal A))
  rw [tested_row] at h
  have e : horizontalMap f = (rowIso (horizontal A)).inv := by
    apply (cancel_mono (rowIso (horizontal A)).hom).mp
    rw [h,Iso.inv_hom_id]
  refine ⟨f,(invertible_iff a (complete _) _).mpr ?_,e⟩
  rw [e]
  exact Inverses.categorical (s := (rowIso _).hom)
    ⟨by rw [Iso.inv_hom_id]; exact ⟨Joyal.forgetBit _,rfl,rfl⟩,
      by rw [Iso.hom_inv_id]; exact ⟨Joyal.forgetBit _,rfl,rfl⟩⟩

theorem recovery_natural (a : CSS.Complete A) (b : CSS.Complete B) (f : Hom A B)
    {s : Hom A (nerve (horizontal A))} {t : Hom B (nerve (horizontal B))}
    (h : horizontalMap s = (rowIso _).inv) (k : horizontalMap t = (rowIso _).inv) :
    Homotopic (f.comp t) (s.comp (map (horizontalMap f))) := by
  let _ := Bisimplicial.Underlying.underlying b
  apply (homotopic_iff a.fibrant (complete _)).mpr
  have r : horizontalMap f ≫ horizontalMap t =
      horizontalMap s ≫ horizontalMap (map (horizontalMap f)) := by
    apply (cancel_mono (rowIso _).hom).mp
    rw [h,k,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,rowIso_natural,
      Iso.inv_hom_id_assoc]
  change Related (horizontalMap f ≫ horizontalMap t) _
  rw [r]
  exact ⟨Joyal.forgetBit _ ≫ horizontalMap (s.comp (map (horizontalMap f))),rfl,rfl⟩

end
end WeakUnits.Geometry.Rectangular
