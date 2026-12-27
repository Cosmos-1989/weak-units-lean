module
public import Geometry.DiagonalParameters
public import Geometry.DiagonalHorns

@[expose] public section

/-! # The Segal maps lift against every small parameter inclusion -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut transpose
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{0} 1} {X Y Z : SSet.{1}} {p : X ⟶ Y}
open Rezk.Kan.CSS (row spine walking origin)
open Rezk.Kan.MG.Inner (horn)

variable {T L : Space.{0} 0} {U : Part T}
open Rezk.Kan.MG.Universal (Param tensorMap Extension)
open Large (lifted)

open Joyal (transpose)
variable {D E : SSet.{1}}

theorem square_lift {i : D ⟶ E} {j : Y ⟶ Z}
    (h : HasLiftingProperty i ((pre j).app X))
    (a : E ⊗ Y ⟶ X) (b : D ⊗ Z ⟶ X)
    (e : i ▷ Y ≫ a = D ◁ j ≫ b) :
    ∃ f : E ⊗ Z ⟶ X, E ◁ j ≫ f = a ∧ i ▷ Z ≫ f = b := by
  have t := congrArg transpose e
  rw [Joyal.transpose_pre,Joyal.transpose_restrict] at t
  have s : CommSq (transpose b) i ((pre j).app X) (transpose a) := ⟨t.symm⟩
  exact ⟨Joyal.untranspose s.lift,
    Joyal.transpose_injective (by rw [Joyal.transpose_restrict,Joyal.transpose_back,s.fac_right]),
    Joyal.transpose_injective (by rw [Joyal.transpose_pre,Joyal.transpose_back,s.fac_left])⟩

theorem spine_all (n : ℕ) (z : (row n).pt (0,()) 1) : (spine n).has (p := (0,())) (k := 1) z := by
  intro i j
  have e : i = j := Subsingleton.elim (α := Fin 1) _ _
  rw [e]
  omega

theorem vertical_spine (n : ℕ) [X.Quasicategory] :
    VerticalExtension (incl (spine n)) X := by
  intro T U a b e _ v
  obtain ⟨f,l,r⟩ := square_lift (spine_llp n ((pre (part U)).app X)) a b e
  refine ⟨f,l,r,?_⟩
  intro z y
  rw [← r] at v
  exact v ⟨z,spine_all n z⟩ y

theorem segal [X.Quasicategory] (n : ℕ) :
    Extension (incl (spine n)) (nerve X) := extension (vertical_spine _)

theorem segal_trivial [X.Quasicategory] (n : ℕ) :
    Trivial (restrict (incl (spine n)) (nerve X)) :=
  (MG.Universal.extension _).mp (segal n)

end
end WeakUnits.Geometry.Rectangular
