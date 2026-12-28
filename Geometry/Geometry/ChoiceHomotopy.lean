module
public import Geometry.RelativeTupleLifts
public import Geometry.ChosenWords

@[expose] public section

/-! # Independence of the strict extension on original arrow spaces -/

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

open Rectangular (pairVertices images sendMaps)

abbrev pairAt (i : original C ⟶ X) (x y : C.Obj) :=
  pairVertices (X := X) (imageVertex i x) (imageVertex i y)

theorem sends_pair (r : quasi C ⟶ X) (e : quasiUnit C ≫ r = i) (x y : C.Obj) :
    images r (pairAt (quasiUnit C) x y) = pairAt i x y := by
  subst i
  exact Rectangular.pair_images r (quasiVertex x) (quasiVertex y)

def readWith (r : quasi C ⟶ X) (e : quasiUnit C ≫ r = i) (x y : C.Obj) :
    HomSpace x y ⟶ imageSpace i x y :=
  readMapping x y ≫ sendMaps r _ _ (sends_pair r e x y)

theorem readWith_spec (a : IsLocalization (marked C) i)
    (r : quasi C ⟶ X) (e : quasiUnit C ≫ r = i) : Reads a (readWith r e) := by
  subst i
  let _ := a.target
  have d := ((isLocalization C).post_iff r).mp a
  exact ⟨afterChoice_detected d, afterChoice_original r, afterChoice_word a⟩

theorem pair_in_image (x y : C.Obj) (k : Fin (1+1)) :
    ∃ z, (quasiUnit C).app _ z = pairAt (quasiUnit C) x y k := by
  fin_cases k
  · exact ⟨CategoryTheory.nerveEquiv.symm (⟨x⟩ : Base C),rfl⟩
  exact ⟨CategoryTheory.nerveEquiv.symm (⟨y⟩ : Base C),rfl⟩

theorem readWith_path [X.Quasicategory] {r s : quasi C ⟶ X}
    (e : quasiUnit C ≫ r = i) (d : quasiUnit C ≫ s = i) (x y : C.Obj) :
    Large.Path (readWith r e x y) (readWith s d x y) := by
  let _ := quasiUnit_mono C
  have h := Rectangular.over_original (isLocalization C) (e.trans d.symm)
    (sends_pair r e x y) (sends_pair s d x y) (pair_in_image x y)
  exact Large.path_pre (A := Rectangular.mapData (pairAt (quasiUnit C) x y))
    (B := Rectangular.mapData (pairAt i x y))
    (C := Tamsamani.fibre (CSS.presentation C) (endpoints x y))
    (.rel _ _ h) (readMapping x y)

end
end WeakUnits.Geometry.Localization
