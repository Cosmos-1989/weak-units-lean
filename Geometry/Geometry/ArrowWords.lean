module
public import Geometry.DirectQuasiMapping
public import Geometry.LocalizedGenerators

@[expose] public section

/-! # Ordinary localization by words on the components of the arrow fibres -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open Rectangular (MappingSpace Maps rowVertices diagonalVertices fromHorizontal
  throughDiagonal includeMaps nextTuple sendMaps sendDiagonal)

open SSet (π₀ mapπ₀)

def wordsInArrows (x y : C.Obj) : C.loc.Hom x y ≃ π₀ (quasiMaps x y) :=
  (wordComponents x y).trans (toArrowComponents x y)

theorem wordsInArrows_apply (x y : C.Obj) (t : C.loc.Hom x y) :
    wordsInArrows x y t = mapπ₀ (readMapping x y) (wordComponents x y t) :=
  (readMapping_components _ _ _).symm

theorem wordsInArrows_generator {x y : C.Obj} (f : C.Hom x y) :
    wordsInArrows (C := C) x y (C.embed.map f) =
      π₀.mk (originalArrow (C := C) x y (originalVertex (C := C) f)) := by
  exact (congrArg (toArrowComponents (C := C) x y) (original_component (C := C) f).symm).trans
    (components_mk x y (originalVertex (C := C) f))

theorem wordsInArrows_map (F : RelFun C D) (x y : C.Obj) (t : C.loc.Hom x y) :
    mapπ₀ (quasiOnMaps F x y) (wordsInArrows x y t) =
      wordsInArrows (F.obj x) (F.obj y) (F.induced.map t) := by
  erw [wordsInArrows_apply,wordsInArrows_apply (C := D) (F.obj x) (F.obj y),
    ← SSet.mapπ₀_comp_apply,
    ← (readMapping_natural F x y).components,SSet.mapπ₀_comp_apply,wordComponents_map]

theorem wordsInArrows_hom (x y : C.Obj) (t : C.loc.Hom x y) :
    arrowHom x y (wordsInArrows x y t) =
      (fromWords C).map (X := ⟨x⟩) (Y := ⟨y⟩) t := by
  rw [wordsInArrows_apply,readMapping_hom,components_arrow]

theorem wordsInArrows_id (x : C.Obj) :
    arrowHom x x (wordsInArrows x x (C.loc.one x)) = 𝟙 _ := by
  rw [wordsInArrows_apply,readMapping_hom,wordComponents_id]

theorem wordsInArrows_comp {x y z : C.Obj} (f : C.loc.Hom x y) (g : C.loc.Hom y z) :
    arrowHom x z (wordsInArrows x z (C.loc.mul f g)) =
      arrowHom x y (wordsInArrows x y f) ≫ arrowHom y z (wordsInArrows y z g) := by
  simp only [wordsInArrows_apply,readMapping_hom,wordComponents_comp]

end
end WeakUnits.Geometry.Localization
