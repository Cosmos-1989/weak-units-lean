module
public import Geometry.CompleteTests
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Geometry.MarkedUniversalProperty
public import WeakUnits.PairedPresentations

@[expose] public section

/-! # The chosen classifying diagram and its complete Segal localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

open Rezk.Kan hiding pre post
variable {K L : SSet.{1}}

open Strings (identification classifying push comparison)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

variable {F : RelFun C D} {G : RelFun D C}

def model (C : Relative.{1,0}) : Local :=
  ⟨project.obj (localized C),complete C⟩

def modelMap (F : RelFun C D) : model C ⟶ model D :=
  ObjectProperty.homMk (project.map (transport F))

theorem model_inverse (d : MG.Paired F G) : modelMap F ≫ modelMap G = 𝟙 _ := by
  apply inclusionHo.map_injective
  have t := d.inverses (MG.presents (identities C)) (MG.presents (identities D))
    (f := CSS.induced F) (g := CSS.induced G) (.refl _) (.refl _)
  exact (identified_write.mpr t.1).symm

def comparisonIso (d : MG.Paired F G) : model C ≅ model D :=
  ⟨modelMap F,modelMap G,model_inverse d,model_inverse d.swap⟩

instance attached (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    IsIso (realizeHo.map (attach C)) :=
  rlp_implies _ (fun _ => attach_universal C)

def reduced (C : Relative.{1,0}) : realizeHo.obj (localized C) ≅ model C :=
  letI : IsIso reflectionAdjunction.counit :=
    CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful reflectionAdjunction
  (asIso reflectionAdjunction.counit).app (model C)

omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] in
theorem reduced_natural (F : RelFun C D) :
    realizeHo.map (transport F) ≫ (reduced D).hom = (reduced C).hom ≫ modelMap F :=
  reflectionAdjunction.counit.naturality (modelMap F)

def identificationHo (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    realizeHo.obj (classifying C) ≅ model C :=
  asIso (realizeHo.map (attach C)) ≪≫ reduced C

theorem identificationHo_natural (F : RelFun C D) :
    realizeHo.map (push F) ≫ (identificationHo D).hom =
      (identificationHo C).hom ≫ modelMap F := by
  change realizeHo.map (push F) ≫ realizeHo.map (attach D) ≫ (reduced D).hom =
    (realizeHo.map (attach C) ≫ (reduced C).hom) ≫ modelMap F
  rw [← Category.assoc,← realizeHo.map_comp,← attach_natural,realizeHo.map_comp,
    Category.assoc,Category.assoc,reduced_natural]

theorem inverse_on_strings (d : MG.Paired F G) :
    realizeHo.map (push F) ≫ realizeHo.map (push G) = 𝟙 _ := by
  apply (cancel_mono (identificationHo C).hom).mp
  rw [Category.assoc,identificationHo_natural,← Category.assoc,identificationHo_natural,
    Category.assoc,model_inverse d,Category.comp_id,Category.id_comp]

def stringIso (d : MG.Paired F G) :
    realizeHo.obj (classifying C) ≅ realizeHo.obj (classifying D) :=
  ⟨realizeHo.map (push F),realizeHo.map (push G),
    inverse_on_strings d,inverse_on_strings d.swap⟩

end
end WeakUnits.Geometry.Localization
