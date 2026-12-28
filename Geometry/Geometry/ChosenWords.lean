module
public import Geometry.ChosenMappingSpace

@[expose] public section

/-! # Mapping space comparison with prescribed generators and words -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

open SSet (π₀ mapπ₀ mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open Rectangular (edgeAt edgeClasses onPair)

omit [(weak C).IsMultiplicative] in
theorem same_word_map {H K : Words C ⥤ X.HomotopyCategory}
    (e : H = K) {x y : Words C} (w : x ⟶ y) : HEq (H.map w) (K.map w) := by
  subst K
  rfl

theorem afterChoice_word [X.Quasicategory] {r : quasi C ⟶ X}
    (a : IsLocalization (marked C) (quasiUnit C ≫ r))
    (x y : C.Obj) (w : C.loc.Hom x y) :
    edgeClasses (X := X) (imageVertex (quasiUnit C ≫ r) x)
      (imageVertex (quasiUnit C ≫ r) y)
      (mapπ₀ (afterChoice r x y) (wordComponents x y w)) =
        (chosenWords a).map (X := ⟨x⟩) (Y := ⟨y⟩) w := by
  rw [afterChoice_hom, components_arrow]
  exact eq_of_heq (same_word_map (chosen_words_map (r := r) a rfl) (x := ⟨x⟩) (y := ⟨y⟩) w)

/-- One comparison of mapping spaces for all original endpoints. Its
values on generators are specified as edges and its action on components
is prescribed on every zigzag. -/
structure Reads (a : IsLocalization (marked C) i)
    (p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y) : Prop where
  comparison : ∀ x y, Detected (p x y)
  generator : ∀ {x y} (f : C.Hom x y),
    edgeAt ((p x y).app (op ⦋0⦌) (originalVertex (C := C) f)) =
      (CategoryTheory.nerve.edgeMk (C := Base C) (x := ⟨x⟩) (y := ⟨y⟩) f).map i
  words : ∀ x y (w : C.loc.Hom x y),
    @edgeClasses X a.target (imageVertex i x) (imageVertex i y)
      (mapπ₀ (p x y) (wordComponents x y w)) =
        (chosenWords a).map (X := ⟨x⟩) (Y := ⟨y⟩) w

theorem reads_in_any_model (a : IsLocalization (marked C) i) : ∃ p, Reads a p := by
  obtain ⟨r, e, d⟩ := from_canonical a
  subst i
  let _ := a.target
  exact ⟨afterChoice r, afterChoice_detected d, afterChoice_original r, afterChoice_word a⟩

end
end WeakUnits.Geometry.Localization
