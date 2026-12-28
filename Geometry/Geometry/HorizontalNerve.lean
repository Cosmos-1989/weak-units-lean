module
public import Geometry.HorizontalDescent
public import Geometry.CategoricalCancellation
public import Geometry.SegalHomotopyGroups

@[expose] public section

/-! # A natural pair of DK equivalences comparing a complete Segal space with the nerve of its row -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open Joyal.Marked (test_comp cancel_right)

theorem categorical_iso [X.Quasicategory] [Y.Quasicategory] (i : X ≅ Y) :
    Categorical i.hom := by
  apply Inverses.categorical (s := i.inv)
  constructor
  · rw [i.hom_inv_id]
    exact SimplicialHo.Same.related ⟨Iso.refl _⟩
  rw [i.inv_hom_id]
  exact SimplicialHo.Same.related ⟨Iso.refl _⟩

theorem row_categorical [X.Quasicategory] : Categorical (rowIso X).hom := by
  let _ := Underlying.underlying (complete X)
  exact categorical_iso _

theorem dk_map [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y} (h : Categorical p) :
    MG.DK (map p) := by
  apply MG.dk (complete X) (complete Y)
  apply (invertible_iff (complete X) (complete Y) _).mpr
  apply cancel_right (row_categorical (X := Y))
  rw [rowIso_natural]
  exact test_comp row_categorical h

/-- A bisimplex restricted along all pairs of simplex operators of equal domain. -/
def toDiagonal (a : Fibrant A) : Hom A (nerve (diag A)) :=
  write (𝟙 _) (respects a _)

theorem toDiagonal_natural (a : Fibrant A) (b : Fibrant B) (f : Hom A B) :
    f.comp (toDiagonal b) = (toDiagonal a).comp (map (onDiag f)) := by
  apply read_injective
  rw [read_pre,read_post,toDiagonal,toDiagonal,read_write,read_write,
    Category.comp_id,Category.id_comp]

theorem row_toDiagonal (a : Fibrant A) :
    horizontalMap (toDiagonal a) ≫ (rowIso (diag A)).hom = embed A := rfl

theorem dk_toDiagonal (a : CSS.Complete A) : MG.DK (toDiagonal a.fibrant) := by
  let _ := quasi a
  apply MG.dk a (complete (diag A))
  apply (invertible_iff a (complete (diag A)) _).mpr
  apply cancel_right (row_categorical (X := diag A))
  rw [row_toDiagonal]
  exact categorical a.fibrant

theorem dk_embed (a : CSS.Complete A) : MG.DK (map (embed A)) := by
  let _ := quasi a
  let _ := Underlying.underlying a
  exact dk_map (categorical a.fibrant)

theorem nerve_embed_natural (f : Hom A B) :
    (map (horizontalMap f)).comp (map (embed B)) =
      (map (embed A)).comp (map (onDiag f)) := by
  rw [← map_comp,← map_comp,embed_natural]

end
end WeakUnits.Geometry.Rectangular
