module
public import Geometry.RealizedProductComparison
public import Geometry.SaturatedModels

@[expose] public section

/-! # Equivalence of an arbitrary localized arrow is detected on a presheaf representative -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

variable {D : Relative.{1,0}} [(weak D).IsMultiplicative]

theorem word_iso_iff (x y : C.Obj) (t : C.loc.Hom x y) :
    IsIso (quasiHom (C := C) x y (wordComponents x y t)) ↔
      IsIso (show (⟨x⟩ : Words C) ⟶ ⟨y⟩ from t) := by
  rw [components_arrow]
  exact (isIso_iff_of_reflects_iso (show (⟨x⟩ : Words C) ⟶ ⟨y⟩ from t) (fromWords C))

theorem iso_detected (F : RelFun C D) (d : Ordinary.Equivalence F.induced)
    (x y : C.Obj) (p : SSet.π₀ (HomSpace (C := C) x y)) :
    IsIso (quasiHom (C := C) x y p) ↔
      IsIso (quasiHom (C := D) (F.obj x) (F.obj y) (SSet.mapπ₀ (onHom F x y) p)) := by
  obtain ⟨t,rfl⟩ := (wordComponents (C := C) x y).surjective p
  erw [wordComponents_map,word_iso_iff,word_iso_iff (C := D) (F.obj x) (F.obj y) (F.induced.map t)]
  let : (Categories.functor F.induced).IsEquivalence := Categories.equivalence d
  exact (isIso_iff_of_reflects_iso (show (⟨x⟩ : Words C) ⟶ ⟨y⟩ from t)
    (Categories.functor F.induced)).symm

open scoped WeakUnits.Geometry.Sites

theorem iso_representative {I : Theta.Cat} (P : Sites.Presented I)
    (F : RelFun C (Sites.models P.models)) (d : Ordinary.Equivalence F.induced)
    {x y : C.Obj} {p : SSet.π₀ (HomSpace (C := C) x y)}
    (f : (Sites.models P.models).Hom (F.obj x) (F.obj y))
    (h : P.sourceComponents (F := F) d.1 x y p = Sites.component f.hom) :
    IsIso (quasiHom (C := C) x y p) ↔ (Sites.models P.models).weak f := by
  erw [iso_detected F d,← P.sourceComponents_commute (F := F) d.1 x y,h,
    P.localComponents_map,components_arrow]
  exact ((exact_marks (saturated_presheaves P.agrees)).homotopy
    (a := ⟨F.obj x⟩) (b := ⟨F.obj y⟩) f).symm

end
end WeakUnits.Geometry.Localization
