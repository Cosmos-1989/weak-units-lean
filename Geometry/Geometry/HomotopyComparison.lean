module
public import Geometry.PathsOnClasses
public import Geometry.MappingResults

@[expose] public section

/-! # The specific pair of functors on homotopy categories and all their maps of hom sets -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}

open SegalFibre (Detected detect)
open Tamsamani
open Bisimplicial.Ho (action obj arrows)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

theorem matched_naturality {X Y : Space.{1} 1} (f : Tamsamani.Hom X Y)
    {x y : MG.Object X} {x' y' : MG.Object Y} (u : f.app x = x') (v : f.app y = y')
    (p : SSet.π₀ (arrows x y)) :
    (action f).map (Ho.arrow x y p) ≫ eqToHom (congrArg (@obj Y) v) =
      eqToHom (congrArg (@obj Y) u) ≫
        Ho.arrow x' y' (SSet.mapπ₀ (Large.induced (MG.matched f u v)) p) := by
  subst x' y'
  erw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp]
  exact Ho.natural f x y p

abbrev HoCat (C : Relative.{1,0}) := Ho.category (CSS.presentation C)

abbrev ho (F : RelFun C D) : HoCat C ⥤ HoCat D := action (CSS.induced F)

abbrev image (x : C.Obj) : HoCat C := obj (vertex x)

def hom (x y : C.Obj) : SSet.π₀ (HomSpace x y) ≃ (image x ⟶ image y) :=
  Ho.homEquiv (CSS.isComplete C) (vertex x) (vertex y)

theorem image_map (F : RelFun C D) (x : C.Obj) :
    (ho F).obj (image x) = image (F.obj x) :=
  congrArg (@obj (CSS.presentation D)) (MG.on_objects F (identities C) (identities D) x)

theorem map_hom (F : RelFun C D) (x y : C.Obj) (p : SSet.π₀ (HomSpace x y)) :
    (ho F).map (hom x y p) ≫ eqToHom (image_map F y) =
      eqToHom (image_map F x) ≫ hom (F.obj x) (F.obj y) (SSet.mapπ₀ (onHom F x y) p) :=
  matched_naturality (CSS.induced F)
    (MG.on_objects F (identities C) (identities D) x)
    (MG.on_objects F (identities C) (identities D) y) p

def paired (d : MG.Paired F G) : HoCat C ≌ HoCat D :=
  let t := d.inverses (MG.presents (identities C)) (MG.presents (identities D))
    (f := CSS.induced F) (g := CSS.induced G) (.refl _) (.refl _)
  Ho.pair (CSS.isComplete C).fibrant (CSS.isComplete D).fibrant t.1 t.2

def Comparison.hoEquivalence (e : Comparison F G) : HoCat C ≌ HoCat D :=
  paired e.diagrams.localized.higher.higher

theorem Comparison.specification (e : Comparison F G) :
    e.hoEquivalence.functor = ho F ∧ e.hoEquivalence.inverse = ho G ∧
    LocalComparison F ∧ LocalComparison G := ⟨rfl,rfl,e.homs⟩

def thetaEquivalence :
    HoCat (Cells.Native.Globular.source 4) ≌ HoCat (Sites.thetaModels 4) :=
  Sites.theorem_1_2.hoEquivalence

def tamsamaniEquivalence (n : ℕ) :
    HoCat (Multi.tamsamani n) ≌ HoCat (Multi.complete n) :=
  (Multi.Global.proposition_15_1 n).hoEquivalence

def corollaryEquivalence :
    HoCat (Cells.Native.Globular.source 4) ≌ HoCat (Multi.tamsamani 4) :=
  Multi.Global.corollary_15_2.hoEquivalence

end
end WeakUnits.Geometry.Localization
