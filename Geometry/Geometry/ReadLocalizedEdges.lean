module
public import Geometry.MappingSpaceAction
public import Geometry.ArrowWords

@[expose] public section

/-! # Agreement with the original edge and its homotopy class -/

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

theorem read_edge (x y : C.Obj) (z : (HomSpace x y) _⦋0⦌) :
    edgeAt ((readMapping x y).app (op ⦋0⦌) z) =
      Ho.asEdge (X := CSS.presentation C) (x := vertex x) (y := vertex y) z := by
  apply SSet.Edge.ext
  rw [readMapping_vertex, Rectangular.edgeAt_val]
  exact originalArrow_value x y z

theorem read_original {x y : C.Obj} (f : C.Hom x y) :
    edgeAt ((readMapping (C := C) x y).app (op ⦋0⦌) (originalVertex (C := C) f)) =
      (CategoryTheory.nerve.edgeMk (C := Base C) (x := ⟨x⟩) (y := ⟨y⟩) f).map (quasiUnit C) := by
  rw [read_edge]
  apply SSet.Edge.ext
  let z := (CategoryTheory.nerve.edgeMk (C := Base C) (x := ⟨x⟩) (y := ⟨y⟩) f).edge
  exact congrArg ((MG.localize (identities C)).app (p := MG.edge) (k := 0))
    (MG.recover (A := C) (string z))

local instance localizedQuasi : (quasi C).Quasicategory := isQuasi C

theorem read_class (x y : C.Obj) (t : π₀ (HomSpace x y)) :
    edgeClasses (X := quasi C) (quasiVertex x) (quasiVertex y)
      (mapπ₀ (readMapping x y) t) = quasiHom x y t := by
  obtain ⟨z,rfl⟩ := π₀.mk_surjective t
  rw [SSet.mapπ₀_mk, Rectangular.edgeClasses_mk, read_edge]
  rfl

theorem arrowHom_intrinsic (x y : C.Obj) (t : π₀ (quasiMaps x y)) :
    arrowHom x y t = edgeClasses (X := quasi C) (quasiVertex x) (quasiVertex y) t := by
  obtain ⟨z,rfl⟩ := (readMapping_detected x y).simplicial.2 t
  exact (readMapping_hom x y z).trans (read_class x y z).symm

end
end WeakUnits.Geometry.Localization
