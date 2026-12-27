module
public import Geometry.SourceMappingClasses
public import Geometry.GridProjection

@[expose] public section

/-! # Morphisms of the three localized sources in terms of ordinary simplicial natural transformations -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open Joyal.Image (Linked Range Onto)
open Joyal.Prism (atPoint endAt Good)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (FullImage Essential into incl)

open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀)

theorem strict_full : Ordinary.FullyFaithful (Sites.realize 4).induced :=
  Sites.theorem_1_2.diagrams.localized.higher.ordinary.1

def strictHom (X Y : (Globular.source 4).Obj) :
    (quasiImage (C := Globular.source 4) X ⟶ quasiImage (C := Globular.source 4) Y) ≃
      π₀ (Mapping ((Sites.realize 4).obj X).obj ((Sites.realize 4).obj Y).obj) :=
  (topTheta 4).sourceHom (F := Sites.realize 4) strict_full X Y

theorem strictHom_map {X Y : (Globular.source 4).Obj} (f : (Globular.source 4).Hom X Y) :
    strictHom X Y ((intoHo (Globular.source 4)).map (X := ⟨X⟩) (Y := ⟨Y⟩) f) =
      component ((Sites.realize 4).map f).hom :=
  (topTheta 4).sourceHom_map (F := Sites.realize 4) strict_full f

def intrinsicHom (X Y : Algebraic.source.Obj) :
    (quasiImage (C := Algebraic.source) X ⟶ quasiImage (C := Algebraic.source) Y) ≃
      π₀ (Mapping (Sites.intrinsic.obj X).obj (Sites.intrinsic.obj Y).obj) :=
  (topTheta 4).sourceHom (F := Sites.intrinsic)
    Sites.intrinsic_comparison.diagrams.localized.higher.ordinary.1 X Y

theorem tamsamani_full (n : ℕ) : Ordinary.FullyFaithful (completedInput n).induced := by
  rw [← Multi.Global.change_index]
  exact (((Multi.Global.inverse n).comp (Multi.forward (Multi.sites_iso n))).localize_both
    (Multi.tamsamani_laws n) (Sites.laws _) (Multi.tamsamani_ids n)
    (Sites.identities _)).ordinary.1

def tamsamaniHom {n : ℕ} (X Y : (Multi.tamsamani n).Obj) :
    (quasiImage (C := Multi.tamsamani n) X ⟶ quasiImage (C := Multi.tamsamani n) Y) ≃
      π₀ (Mapping ((completedInput n).obj X).obj ((completedInput n).obj Y).obj) :=
  (truncatedGrid n).sourceHom (F := completedInput n) (tamsamani_full n) X Y

theorem tamsamaniHom_map {n : ℕ} {X Y : (Multi.tamsamani n).Obj} (f : (Multi.tamsamani n).Hom X Y) :
    tamsamaniHom X Y ((intoHo (Multi.tamsamani n)).map (X := ⟨X⟩) (Y := ⟨Y⟩) f) =
      component ((completedInput n).map f).hom :=
  (truncatedGrid n).sourceHom_map (F := completedInput n) (tamsamani_full n) f

def strictToDiagrams : quasi (Globular.source 4) ⟶ Multi.Global.localTypes (truncatedGrid 4) :=
  inducedQuasi (Multi.realize 4) ≫ into (inducedQuasi (Multi.Global.includeAll (truncatedGrid 4)))

def diagramsToStrict : Multi.Global.localTypes (truncatedGrid 4) ⟶ quasi (Globular.source 4) :=
  incl (inducedQuasi (Multi.Global.includeAll (truncatedGrid 4))) ≫
    inducedQuasi (Multi.Global.localize (truncatedGrid 4)) ≫ inducedQuasi Multi.choose

theorem strict_diagram_pair : Pair strictToDiagrams diagramsToStrict :=
  (Multi.Global.ambientReflection (truncatedGrid 4)).full.compose
    Multi.globular.localizedComparison.equivalence

theorem corollary_15_2_presheaves :
    Pair (strictToDiagrams ≫ Multi.Global.outOfDiagrams 4)
      (Multi.Global.intoDiagrams 4 ≫ diagramsToStrict) :=
  Joyal.Image.pair_comp strict_diagram_pair (Multi.Global.proposition_15_1_presheaves 4).swap

end
end WeakUnits.Geometry.Localization
