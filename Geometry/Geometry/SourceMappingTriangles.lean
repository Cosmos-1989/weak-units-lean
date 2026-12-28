module
public import Geometry.SourceMappingSpaces
public import WeakUnits.SingleHomotopy

@[expose] public section

/-! # The localization triangle is witnessed by a single simplicial homotopy -/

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

open Ordinary (Relative RelFun)
open WeakUnits.Geometry.Localization (onHom)
variable {C : Relative.{1,0}} [(Categories.weak C).IsMultiplicative]
    {F : RelFun C (Sites.models P.models)}

theorem simplicial_homotopy {A B : Tamsamani.Space.{1} 0} {a b : Tamsamani.Hom A B}
    (e : Homotopic a b) (h : Rezk.Kan.Fibrant B) :
    Nonempty (SSet.Homotopy (Large.induced a) (Large.induced b)) := by
  obtain ⟨w,rfl,rfl⟩ := e.single h
  exact ⟨Large.asHomotopy w⟩

theorem mapping_triangle (F : RelFun C (Sites.models P.models)) (x y : C.Obj) :
    Nonempty (SSet.Homotopy (onHom F x y)
      (P.toMapping F x y ≫ P.mapToHomSpace (F.obj x) (F.obj y))) := by
  have h := P.return_homotopy (F.obj x) (F.obj y)
  exact simplicial_homotopy (h.pre (MG.action F (WeakUnits.Geometry.Localization.identities C)
    (Sites.identities _) x y)) (MG.maps_kan (Sites.identities _) _ _)

theorem toMapping_generator (d : Ordinary.FullyFaithful F.induced) {x y : C.Obj} (f : C.Hom x y) :
    π₀.mk ((P.toMapping F x y).app (op ⦋0⦌) (originalVertex (C := C) f)) =
      raiseComponents _ (component (F.map f).hom) := by
  rw [← SSet.mapπ₀_mk,P.toMapping_components d,original_component]
  exact congrArg (raiseComponents _) ((P.source_components_words (F := F) d x y _).trans
    (P.sourceWords_map (F := F) d f))

/-- All components are taken at the displayed simplicial map. -/
structure Computes (F : RelFun C (Sites.models P.models)) : Prop where
  equivalence : ∀ x y, Detected (P.toMapping F x y)
  triangle : ∀ x y, Nonempty (SSet.Homotopy (onHom F x y)
    (P.toMapping F x y ≫ P.mapToHomSpace (F.obj x) (F.obj y)))
  generators : ∀ {x y} (f : C.Hom x y),
    (P.toMapping F x y).app (op ⦋0⦌) (originalVertex (C := C) f) =
      ULift.up (Sites.vertices _ _ (F.map f).hom)
  ordinary : ∀ {x y} (f : C.Hom x y),
    π₀.mk ((P.toMapping F x y).app (op ⦋0⦌) (originalVertex (C := C) f)) =
      raiseComponents _ (component (F.map f).hom)
  words : ∀ (d : Ordinary.FullyFaithful F.induced) (x y) c,
    mapπ₀ (P.toMapping F x y) c = raiseComponents _ (P.sourceComponents d x y c)

theorem computes (e : MG.Equivalence F) (d : Ordinary.FullyFaithful F.induced) : P.Computes F :=
  ⟨P.toMapping_equivalence e,P.mapping_triangle F,P.vertex_exact F,P.toMapping_generator d,P.toMapping_components⟩

end
end WeakUnits.Geometry.Sites.Presented
