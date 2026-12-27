module
public import Geometry.PresheafWordReduction

@[expose] public section

/-! # Components of mapping spaces of simplicial presheaves and of their localizations -/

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

def forgetWords (X Y : (Sites.models P.models).Obj) :
    (Sites.models P.models).loc.Hom X Y ≃ P.ambient.loc.Hom X.obj Y.obj :=
  Equiv.ofBijective P.forget.induced.map
    (P.comparison.diagrams.localized.higher.swap.ordinary.1 X Y)

def modelWords (X Y : (Sites.models P.models).Obj) :
    π₀ (Mapping X.obj Y.obj) ≃ (Sites.models P.models).loc.Hom X Y :=
  (P.componentsToWords X.obj Y.property).trans (P.forgetWords X Y).symm

theorem modelWords_map (f : (Sites.models P.models).Hom U V) :
    P.modelWords U V (component f.hom) = (Sites.models P.models).embed.map f := by
  apply (P.forgetWords U V).injective
  exact ((P.forgetWords U V).apply_symm_apply _).trans (P.componentsToWords_map V.property f.hom)

theorem modelWords_one (U : (Sites.models P.models).Obj) :
    P.modelWords U U (component (𝟙 U.obj)) = (Sites.models P.models).loc.one U :=
  P.modelWords_map (U := U) (V := U) ((Sites.models P.models).one U)

theorem modelWords_comp (a : π₀ (Mapping U.obj V.obj)) (b : π₀ (Mapping V.obj W.obj)) :
    P.modelWords U W (compose a b) =
      (Sites.models P.models).loc.mul (P.modelWords U V a) (P.modelWords V W b) := by
  obtain ⟨f,rfl⟩ := component_surjective _ _ a
  obtain ⟨g,rfl⟩ := component_surjective _ _ b
  rw [compose_components]
  let x : (Sites.models P.models).Hom U V := homMk f
  let y : (Sites.models P.models).Hom V W := homMk g
  change P.modelWords U W (component (((Sites.models P.models).mul x y).hom)) =
    (Sites.models P.models).loc.mul (P.modelWords U V (component x.hom))
      (P.modelWords V W (component y.hom))
  rw [P.modelWords_map,P.modelWords_map,P.modelWords_map]
  exact (Sites.models P.models).embed.mul x y

def localComponents (U V : (Sites.models P.models).Obj) :
    π₀ (Mapping U.obj V.obj) ≃ π₀ (HomSpace (C := Sites.models P.models) U V) :=
  (P.modelWords U V).trans (wordComponents U V)

theorem localComponents_map (f : (Sites.models P.models).Hom U V) :
    P.localComponents U V (component f.hom) =
      wordComponents (C := Sites.models P.models) U V ((Sites.models P.models).embed.map f) :=
  congrArg (wordComponents (C := Sites.models P.models) U V) (P.modelWords_map f)

def ambientComponents (A : Full I) (h : P.models B) :
    π₀ (Mapping A B) ≃ π₀ (HomSpace (C := P.ambient) A B) :=
  (P.componentsToWords A h).trans (wordComponents (C := P.ambient) _ _)

end Presented
end
end WeakUnits.Geometry.Sites
