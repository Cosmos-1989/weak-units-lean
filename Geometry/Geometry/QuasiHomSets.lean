module
public import Geometry.QuasiUnit
public import Geometry.RawNaturality

@[expose] public section

/-! # Computing hom sets for the original objects on the underlying quasicategory -/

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
open Bisimplicial.Ho (action arrow obj arrows)

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open SimplicialHo (Inverses Categorical)
open Underlying (byMap parameter)

open Ho (rawObject rawAction rawArrow)

theorem matched_raw {X Y : Space.{1} 1} (d : Fibrant X) (e : Fibrant Y)
    (f : Tamsamani.Hom X Y) {x y : MG.Object X} {x' y' : MG.Object Y}
    (u : f.app x = x') (v : f.app y = y') (p : SSet.π₀ (arrows x y)) :
    (rawAction f).map (rawArrow d x y p) ≫ eqToHom (congrArg (@rawObject Y) v) =
      eqToHom (congrArg (@rawObject Y) u) ≫
        rawArrow e x' y' (SSet.mapπ₀ (Large.induced (MG.matched f u v)) p) := by
  subst x' y'
  erw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp]
  exact Ho.raw_natural d e f x y p

abbrev quasiImage (x : C.Obj) : (quasi C).HomotopyCategory := rawObject (vertex x)

theorem image_of_base (x : Base C) :
    (intoHo C).obj x = quasiImage (C := C) x.val := rfl

def quasiHom (x y : C.Obj) :
    SSet.π₀ (HomSpace x y) ≃ (quasiImage x ⟶ quasiImage y) :=
  Ho.rawEquiv (CSS.isComplete C) (vertex x) (vertex y)

theorem quasiImage_map (F : RelFun C D) (x : C.Obj) :
    (SSet.mapHomotopyCategory (inducedQuasi F)).obj (quasiImage x) =
      quasiImage (F.obj x) :=
  congrArg (@rawObject (CSS.presentation D)) (MG.on_objects F (identities C) (identities D) x)

theorem map_quasiHom (F : RelFun C D) (x y : C.Obj) (p : SSet.π₀ (HomSpace x y)) :
    (SSet.mapHomotopyCategory (inducedQuasi F)).map (quasiHom x y p) ≫
      eqToHom (quasiImage_map F y) =
        eqToHom (quasiImage_map F x) ≫
          quasiHom (F.obj x) (F.obj y) (SSet.mapπ₀ (onHom F x y) p) :=
  matched_raw (CSS.isComplete C).fibrant (CSS.isComplete D).fibrant (CSS.induced F)
    (MG.on_objects F (identities C) (identities D) x)
    (MG.on_objects F (identities C) (identities D) y) p

def toComponents (C : Relative.{1,0}) : (quasi C).HomotopyCategory ≌ HoCat C :=
  Ho.reduction (CSS.isComplete C)

theorem respects_hom (x y : C.Obj) (p : SSet.π₀ (HomSpace x y)) :
    (toComponents C).functor.map (quasiHom x y p) = hom x y p :=
  Ho.project_arrow (CSS.isComplete C).fibrant p

omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] in
theorem respects_map (F : RelFun C D) :
    SSet.mapHomotopyCategory (inducedQuasi F) ⋙ (toComponents D).functor =
      (toComponents C).functor ⋙ ho F := Ho.commutes (CSS.induced F)

end
end WeakUnits.Geometry.Localization
