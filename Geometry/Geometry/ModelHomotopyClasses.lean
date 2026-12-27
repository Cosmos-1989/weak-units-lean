module
public import Geometry.LocalMappingComponents

@[expose] public section

/-! # Ordinary localization by taking components of enriched homs -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Ordinary (Relative RelFun)
open ObjectProperty (homMk)
open Categories (Base weak localizer)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi UnitTransformation ReflectionData)
open Joyal.Image (FullImage Range Essential into incl)

namespace Presented
variable {I : Theta.Cat} {A B T : Full I} {P Q : Presented I}

open WeakUnits.Geometry.Localization (ExactMarks exact_marks saturated_presheaves)
open scoped WeakUnits.Geometry.Sites.Presented

open Categories (Words includeWords)
open WeakUnits.Geometry.Localization (wordComponents HomSpace)
open SSet (π₀ mapπ₀)
variable (P : Presented I)

variable {U V W : (Sites.models P.models).Obj}

open WeakUnits.Geometry.Localization (quasiHom quasiImage components_arrow
  wordComponents_comp wordComponents_id intoHo)

def modelHo : Base (Sites.models P.models) ⥤ P.Local where
  obj X := ⟨(project I).obj X.val.obj,X.val.property⟩
  map f := homMk (component f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem modelHo_inverts : (weak (Sites.models P.models)).IsInvertedBy P.modelHo :=
  fun X Y f w => by
    have : IsIso (P.inclusion.map (P.modelHo.map f)) :=
      (invertible f.hom (P.agrees.fibrant X.val.property)
        (P.agrees.fibrant Y.val.property)).mp w
    exact isIso_of_reflects_iso _ P.inclusion

def wordModel : Words (Sites.models P.models) ⥤ P.Local :=
  Categories.lift P.modelHo P.modelHo_inverts

theorem wordModel_map (t : π₀ (Mapping U.obj V.obj)) :
    P.wordModel.map (X := ⟨U⟩) (Y := ⟨V⟩) (P.modelWords U V t) = homMk t := by
  obtain ⟨f,rfl⟩ := component_surjective _ _ t
  let g : (Sites.models P.models).Hom U V := homMk f
  change P.wordModel.map (X := ⟨U⟩) (Y := ⟨V⟩)
    (P.modelWords U V (component g.hom)) = homMk (component f)
  rw [P.modelWords_map]
  rfl

instance wordModel_equivalence : P.wordModel.IsEquivalence where
  faithful := ⟨by
    rintro ⟨U⟩ ⟨V⟩ f g e
    obtain ⟨s,rfl⟩ := (P.modelWords U V).surjective f
    obtain ⟨t,rfl⟩ := (P.modelWords U V).surjective g
    erw [P.wordModel_map,P.wordModel_map] at e
    exact congrArg (P.modelWords U V) (congrArg (fun z => z.hom) e)⟩
  full := ⟨by
    rintro ⟨U⟩ ⟨V⟩ f
    exact ⟨P.modelWords U V f.hom,P.wordModel_map _⟩⟩
  essSurj := ⟨fun X => ⟨⟨⟨X.obj.val,X.property⟩⟩,⟨Iso.refl _⟩⟩⟩

instance localizes : P.modelHo.IsLocalization (weak (Sites.models P.models)) :=
  CategoryTheory.Functor.IsLocalization.of_equivalence_target
    (includeWords (Sites.models P.models)) _ _ P.wordModel.asEquivalence
    (eqToIso (Categories.factor _ _))

def localHom (U V : (Sites.models P.models).Obj) :
    π₀ (Mapping U.obj V.obj) ≃ (quasiImage (C := Sites.models P.models) U ⟶
      quasiImage (C := Sites.models P.models) V) :=
  (P.localComponents U V).trans (quasiHom U V)

theorem localHom_one (U : (Sites.models P.models).Obj) :
    P.localHom U U (component (𝟙 U.obj)) = 𝟙 _ := by
  unfold localHom localComponents
  rw [Equiv.trans_apply,Equiv.trans_apply,P.modelWords_one,wordComponents_id]

theorem localHom_comp (a : π₀ (Mapping U.obj V.obj)) (b : π₀ (Mapping V.obj W.obj)) :
    P.localHom U W (compose a b) = P.localHom U V a ≫ P.localHom V W b := by
  unfold localHom localComponents
  simp only [Equiv.trans_apply]
  rw [P.modelWords_comp,wordComponents_comp]

theorem localHom_map (f : (Sites.models P.models).Hom U V) :
    P.localHom U V (component f.hom) = (intoHo (Sites.models P.models)).map
      (X := ⟨U⟩) (Y := ⟨V⟩) f := by
  rw [localHom,Equiv.trans_apply,P.localComponents_map]
  exact components_arrow (C := Sites.models P.models) U V ((Sites.models P.models).embed.map f)

end Presented
end
end WeakUnits.Geometry.Sites
