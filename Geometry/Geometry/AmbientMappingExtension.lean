module
public import Geometry.SourceMappingTriangles
public import WeakUnits.DerivedAssociator

@[expose] public section

/-! # Derived mapping spaces for two arbitrary simplicial presheaves -/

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
variable {I : Theta.Cat} (P : Presented I) {A B D L : Full I}

open scoped WeakUnits.Geometry.Sites.Presented
open SSet (π₀ mapπ₀)
open WeakUnits.Geometry.Localization (originalVertex original_component wordComponents onHom)
open Large (raiseComponents)
open Rezk.Kan.Enriched

abbrev derived (A B : Full I) := Mapping A (P.replacement.obj B)

abbrev derivedSpace (A B : Full I) := Reflection.derived P.theory (read A) (read B)

def arrows (A B : Full I) :
    Tamsamani.Hom (Tamsamani.Zero.pointwise (P.ambient.Hom A B)) (P.derivedSpace A B) :=
  ⟨fun {_ k} f => Reflection.ofArrow P.theory k (readMap f),fun _ _ _ => rfl⟩

theorem arrows_mono (A B : Full I) : Rezk.Kan.Mono (P.arrows A B) := by
  intro p k a b h
  exact read_injective (Reflection.mark_mono P.theory (read A) (read B)
    p k (a₁ := readMap a) (a₂ := readMap b) h)

def extended (A B : Full I) :
    Tamsamani.Hom (P.derivedSpace A B) (P.arrowSpace (P.toModels.obj A) (P.toModels.obj B)) :=
  (Reflection.extendMap P.theory (read A) (read B)).comp (P.originalMap (P.toModels.obj A) (P.toModels.obj B))

theorem extended_invertible (A B : Full I) : Invertible (P.extended A B) :=
  (Reflection.extend_equiv P.theory (read A) (read B)).comp (P.originalEquivalence (P.toModels.obj A) (P.toModels.obj B))

theorem extended_point (k : ℕ) (f : A ⟶ B) :
    (P.extended A B).app ((P.arrows A B).app (p := ()) (k := k) f) =
      (MG.localizedPoints (Sites.identities P.models) (P.toModels.obj A) (P.toModels.obj B)).app
        (p := ()) (k := k) (P.toModels.map f) := by
  refine Eq.trans ?_ (app_eq (n := 0) (p := ()) (k := k)
    (P.under_points (P.toModels.obj A) (P.toModels.obj B)) (P.toModels.map f))
  exact congrArg ((P.originalMap (P.toModels.obj A) (P.toModels.obj B)).app (p := ()) (k := k))
    (Reflection.rep_arrow P.theory (k := k) (readMap f))

abbrev ambientSpace (A B : Full I) := MG.maps P.ids A B

theorem derived_comparison (A B : Full I) :
    ∃ e : Tamsamani.Hom (P.derivedSpace A B) (P.ambientSpace A B),
      Invertible e ∧ (P.arrows A B).comp e = MG.localizedPoints P.ids A B ∧
        Homotopic (e.comp (MG.action P.toModels P.ids (Sites.identities _) A B)) (P.extended A B) :=
  MG.lift_comparison _ _ P.comparison.diagrams.localized.higher.infinity _
    (P.arrows_mono A B) _ (P.extended_invertible A B) (fun {k} => P.extended_point k)

end
end WeakUnits.Geometry.Sites.Presented
