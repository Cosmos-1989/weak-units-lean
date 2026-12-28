module
public import Geometry.ChosenHomotopyCategory

@[expose] public section

/-! # A single map to the arrow space of a chosen model -/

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

abbrev imageVertex (i : original C ⟶ X) (x : C.Obj) : X _⦋0⦌ :=
  i.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm (⟨x⟩ : Base C))

abbrev imageSpace (i : original C ⟶ X) (x y : C.Obj) :=
  Rectangular.MappingSpace X (imageVertex i x) (imageVertex i y)

def afterChoice (r : quasi C ⟶ X) (x y : C.Obj) :
    HomSpace x y ⟶ imageSpace (quasiUnit C ≫ r) x y :=
  readMapping x y ≫ onPair r (quasiVertex x) (quasiVertex y)

theorem afterChoice_detected [X.Quasicategory] {r : quasi C ⟶ X}
    (h : Categorical r) (x y : C.Obj) : Detected (afterChoice r x y) := by
  let _ := isQuasi C
  exact Large.detect_composite
    (A := Tamsamani.fibre (CSS.presentation C) (endpoints x y))
    (B := Rectangular.mapData (Rectangular.pairVertices (X := quasi C)
      (quasiVertex x) (quasiVertex y)))
    (C := Rectangular.mapData (Rectangular.pairVertices (X := X)
      (r.app _ (quasiVertex x)) (r.app _ (quasiVertex y))))
    (f := readMapping x y) (p := onPair r (quasiVertex x) (quasiVertex y))
    (readMapping_detected x y).homotopy
    (Rectangular.onPair_detected r (quasiVertex x) (quasiVertex y) h).homotopy

theorem afterChoice_original (r : quasi C ⟶ X) {x y : C.Obj} (f : C.Hom x y) :
    edgeAt ((afterChoice r x y).app (op ⦋0⦌) (originalVertex (C := C) f)) =
      (CategoryTheory.nerve.edgeMk (C := Base C) (x := ⟨x⟩) (y := ⟨y⟩) f).map (quasiUnit C ≫ r) := by
  have h := Rectangular.edgeAt_natural r
    ((readMapping x y).app (op ⦋0⦌) (originalVertex (C := C) f))
  rw [read_original] at h
  exact h

theorem afterChoice_hom [X.Quasicategory] (r : quasi C ⟶ X) (x y : C.Obj)
    (t : π₀ (HomSpace x y)) :
    edgeClasses (X := X) (imageVertex (quasiUnit C ≫ r) x)
      (imageVertex (quasiUnit C ≫ r) y) (mapπ₀ (afterChoice r x y) t) =
      (mapHomotopyCategory r).map (quasiHom x y t) := by
  let _ := isQuasi C
  erw [afterChoice, SSet.mapπ₀_comp_apply]
  exact (Rectangular.edgeClasses_natural r (mapπ₀ (readMapping x y) t)).trans
    (congrArg (mapHomotopyCategory r).map (read_class x y t))

end
end WeakUnits.Geometry.Localization
