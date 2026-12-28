module
public import Geometry.PresheafMappingSpaces
public import Geometry.LocalizedGenerators
public import Geometry.RaisedComponents
public import Geometry.SourceMappingClasses

@[expose] public section

/-! # The mapping space comparison induces the word presentation on components -/

namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Rezk.Kan
open WeakUnits.Geometry.Localization (HomSpace)
open WeakUnits.Geometry.Localization.Enrichment (presents)
open WeakUnits.Geometry.Bisimplicial.SegalFibre (Detected)
open scoped WeakUnits.Geometry.Sites
open TupleFrame (enter leave)
variable {I : Theta.Cat} (P : Presented I) {X Y : (Sites.models P.models).Obj}

open SSet (π₀ mapπ₀)
open WeakUnits.Geometry.Localization (originalVertex original_component wordComponents)
open Large (raiseComponents)

theorem original_components (X Y : (Sites.models P.models).Obj)
    (c : π₀ (Mapping X.obj Y.obj)) :
    mapπ₀ (P.mapToHomSpace X Y) (raiseComponents _ c) = P.localComponents X Y c := by
  obtain ⟨f,rfl⟩ := component_surjective X.obj Y.obj c
  let g : (Sites.models P.models).Hom X Y := ObjectProperty.homMk f
  refine Eq.trans ?_ (P.localComponents_map g).symm
  refine Eq.trans ?_ (original_component (C := Sites.models P.models) g)
  exact congrArg (π₀.mk (X := HomSpace (C := Sites.models P.models) X Y)) (P.original_point g)

theorem compare_components {C : Ordinary.Relative.{1,0}} [(Categories.weak C).IsMultiplicative]
    {F : Ordinary.RelFun C (Sites.models P.models)} (d : Ordinary.FullyFaithful F.induced)
    (x y : C.Obj) (c : π₀ (HomSpace (C := C) x y)) :
    mapπ₀ (P.mapToHomSpace (F.obj x) (F.obj y))
      (raiseComponents _ (P.sourceComponents d x y c)) =
        mapπ₀ (WeakUnits.Geometry.Localization.onHom F x y) c :=
  (P.original_components _ _ _).trans (P.sourceComponents_commute d x y c)

end
end WeakUnits.Geometry.Sites.Presented
