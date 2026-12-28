module
public import Geometry.OriginalComponents
public import WeakUnits.RelativeInverse
public import WeakUnits.LocalizedInclusions
public import WeakUnits.ReflectedMappingTests

@[expose] public section

/-! # Simplicial maps from the source localization to the original presheaf complexes -/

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

theorem prescribed_return (X Y : (Sites.models P.models).Obj) :
    ∃ r : Tamsamani.Hom (P.arrowSpace X Y) (P.raw X Y),
      (MG.localizedPoints (Sites.identities _) X Y).comp r = P.constantArrows X Y ∧
      Homotopic (Tamsamani.Hom.id _) ((P.originalMap X Y).comp r) ∧
      Homotopic (Tamsamani.Hom.id _) (r.comp (P.originalMap X Y)) :=
  (P.originalEquivalence X Y).prescribed
    (Enriched.Reflection.kan P.theory (read X.obj) ((P.agrees.objects _).mp Y.property))
    (MG.localized_mono (Sites.identities _) X Y) (P.under_points X Y)

def returnMap (X Y : (Sites.models P.models).Obj) :
    Tamsamani.Hom (P.arrowSpace X Y) (P.raw X Y) :=
  (P.prescribed_return X Y).choose

theorem return_under_points (X Y : (Sites.models P.models).Obj) :
    (MG.localizedPoints (Sites.identities _) X Y).comp (P.returnMap X Y) =
      P.constantArrows X Y :=
  (P.prescribed_return X Y).choose_spec.1

theorem return_homotopy (X Y : (Sites.models P.models).Obj) :
    Homotopic (Tamsamani.Hom.id _) ((P.returnMap X Y).comp (P.originalMap X Y)) :=
  (P.prescribed_return X Y).choose_spec.2.2

theorem returnEquivalence (X Y : (Sites.models P.models).Obj) :
    Invertible (P.returnMap X Y) :=
  ⟨P.originalMap X Y,P.return_homotopy X Y,(P.prescribed_return X Y).choose_spec.2.1⟩

def pullToModels (F : RelFun C (Sites.models P.models)) (x y : C.Obj) :
    Tamsamani.Hom (MG.maps (WeakUnits.Geometry.Localization.identities C) x y)
      (P.raw (F.obj x) (F.obj y)) :=
  (MG.action F (WeakUnits.Geometry.Localization.identities C) (Sites.identities _) x y).comp
    (P.returnMap _ _)

def toMapping (F : RelFun C (Sites.models P.models)) (x y : C.Obj) :
    HomSpace (C := C) x y ⟶ Large.upSet (Mapping (F.obj x).obj (F.obj y).obj) :=
  Large.induced ((P.pullToModels F x y).comp (enter _))

theorem pull_point (F : RelFun C (Sites.models P.models)) {x y : C.Obj}
    (f : C.Hom x y) (k : ℕ) :
    (P.pullToModels F x y).app
        ((MG.localizedPoints (WeakUnits.Geometry.Localization.identities C) x y).app
          (p := ()) (k := k) f) =
      Parameters.const (Pasting.simplex k) (readMap (F.map f).hom) :=
  (congrArg (P.returnMap (F.obj x) (F.obj y)).app
    (MG.action_point F (WeakUnits.Geometry.Localization.identities C)
      (Sites.identities _) f k)).trans
    (app_eq (n := 0) (p := ()) (k := k) (P.return_under_points _ _) (F.map f))

theorem vertex_exact (F : RelFun C (Sites.models P.models)) {x y : C.Obj} (f : C.Hom x y) :
    (P.toMapping F x y).app (op ⦋0⦌) (originalVertex (C := C) f) =
      ULift.up (Sites.vertices _ _ (F.map f).hom) :=
  congrArg ULift.up (P.pull_point F f 0)

theorem toMapping_equivalence (d : MG.Equivalence F) (x y : C.Obj) :
    Detected (P.toMapping F x y) := by
  have i : Invertible (enter (P.raw (F.obj x) (F.obj y))) := ⟨leave _,.refl _,.refl _⟩
  have l := MG.mapping_equivalence (WeakUnits.Geometry.Localization.identities C)
    (Sites.identities _) d x y
  exact Bisimplicial.SegalFibre.detect ((l.comp (P.returnEquivalence _ _)).comp i)

theorem toMapping_commutes (F : RelFun C (Sites.models P.models)) (x y : C.Obj) :
    Large.Path (onHom F x y)
      (P.toMapping F x y ≫ P.mapToHomSpace (F.obj x) (F.obj y)) := by
  have h := P.return_homotopy (F.obj x) (F.obj y)
  exact Large.path (h.pre (MG.action F (WeakUnits.Geometry.Localization.identities C)
    (Sites.identities _) x y))

theorem toMapping_components (d : Ordinary.FullyFaithful F.induced)
    (x y : C.Obj) (c : π₀ (HomSpace (C := C) x y)) :
    mapπ₀ (P.toMapping F x y) c = raiseComponents _ (P.sourceComponents d x y c) := by
  apply (P.original_maps (F.obj x) (F.obj y)).simplicial.1
  rw [P.compare_components d x y c]
  exact (SSet.mapπ₀_comp_apply (P.toMapping F x y)
    (P.mapToHomSpace (F.obj x) (F.obj y)) c).symm.trans
    ((P.toMapping_commutes F x y).components c).symm

end
end WeakUnits.Geometry.Sites.Presented
