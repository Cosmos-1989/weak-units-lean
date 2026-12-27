module
public import Geometry.ModelHomotopyClasses

@[expose] public section

/-! # Computing arrows in a relative source using the realized diagrams -/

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

variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]
variable {F : RelFun C (Sites.models P.models)}
variable (d : Ordinary.FullyFaithful F.induced)

def sourceWords (X Y : C.Obj) :
    C.loc.Hom X Y ≃ π₀ (Mapping (F.obj X).obj (F.obj Y).obj) :=
  (Equiv.ofBijective F.induced.map (d X Y)).trans (P.modelWords (F.obj X) (F.obj Y)).symm

omit [(weak C).IsMultiplicative] in
theorem model_source {X Y : C.Obj} (t : C.loc.Hom X Y) :
    P.modelWords (F.obj X) (F.obj Y) (P.sourceWords d X Y t) = F.induced.map t :=
  (P.modelWords _ _).apply_symm_apply _

omit [(weak C).IsMultiplicative] in
theorem sourceWords_map {X Y : C.Obj} (f : C.Hom X Y) :
    P.sourceWords d X Y (C.embed.map f) = component (F.map f).hom := by
  apply (P.modelWords (F.obj X) (F.obj Y)).injective
  exact ((P.modelWords _ _).apply_symm_apply _).trans (P.modelWords_map (F.map f)).symm

omit [(weak C).IsMultiplicative] in
theorem sourceWords_comp {X Y Z : C.Obj} (a : C.loc.Hom X Y) (b : C.loc.Hom Y Z) :
    P.sourceWords d X Z (C.loc.mul a b) =
      compose (P.sourceWords d X Y a) (P.sourceWords d Y Z b) := by
  apply (P.modelWords (F.obj X) (F.obj Z)).injective
  rw [P.modelWords_comp]
  erw [P.model_source,P.model_source,P.model_source]
  exact F.induced.mul a b

def sourceComponents (X Y : C.Obj) :
    π₀ (HomSpace (C := C) X Y) ≃ π₀ (Mapping (F.obj X).obj (F.obj Y).obj) :=
  (wordComponents (C := C) X Y).symm.trans (P.sourceWords d X Y)

theorem source_components_words (X Y : C.Obj) (w : C.loc.Hom X Y) :
    P.sourceComponents d X Y (wordComponents (C := C) X Y w) = P.sourceWords d X Y w :=
  congrArg (P.sourceWords d X Y) ((wordComponents (C := C) X Y).symm_apply_apply w)

theorem sourceComponents_commute (X Y : C.Obj) (t : π₀ (HomSpace (C := C) X Y)) :
    P.localComponents (F.obj X) (F.obj Y) (P.sourceComponents d X Y t) =
      mapπ₀ (WeakUnits.Geometry.Localization.onHom F X Y) t := by
  obtain ⟨w,rfl⟩ := (wordComponents (C := C) X Y).surjective t
  rw [WeakUnits.Geometry.Localization.wordComponents_map]
  rw [P.source_components_words]
  exact congrArg (wordComponents (C := Sites.models P.models) (F.obj X) (F.obj Y))
    (P.model_source d w)

def sourceHom (X Y : C.Obj) :
    (quasiImage (C := C) X ⟶ quasiImage (C := C) Y) ≃
      π₀ (Mapping (F.obj X).obj (F.obj Y).obj) :=
  (quasiHom (C := C) X Y).symm.trans (P.sourceComponents d X Y)

theorem sourceHom_map {X Y : C.Obj} (f : C.Hom X Y) :
    P.sourceHom d X Y ((intoHo C).map (X := ⟨X⟩) (Y := ⟨Y⟩) f) = component (F.map f).hom := by
  have e : (intoHo C).map (X := ⟨X⟩) (Y := ⟨Y⟩) f =
      quasiHom (C := C) X Y (wordComponents X Y (C.embed.map f)) :=
    (components_arrow (C := C) X Y (C.embed.map f)).symm
  rw [e,sourceHom,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (P.source_components_words d X Y _).trans (P.sourceWords_map d f)

end Presented
end
end WeakUnits.Geometry.Sites
