module
public import Geometry.StrictLocalizationTests
public import Geometry.MarkedSourceChange
public import Geometry.QuasiFunctorResults

@[expose] public section

/-! # The marked nerve map is an infinity-categorical localization for all quasicategory targets -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

abbrev original (C : Relative.{1,0}) := CategoryTheory.nerve (Base C)

def marked (C : Relative.{1,0}) (e : (original C) _⦋1⦌) : Prop :=
  weak C (e.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

def originalIso (C : Relative.{1,0}) : original C ≅ Ho.horizontal (MG.ordinary C) where
  hom := Functor.whiskerRight (plain C).inv ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  inv := Functor.whiskerRight (plain C).hom ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  hom_inv_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact (chains C _).apply_symm_apply x
  inv_hom_id := rfl

variable [(weak C).IsMultiplicative]

theorem actual_unit (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    (originalIso C).hom ≫ Ho.horizontalMap (MG.localize (identities C)) = quasiUnit C := rfl

theorem extension_test (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    ExtensionTest (marked C) (quasiUnit C) :=
  (Rectangular.completion_test (identities C)).preIso (originalIso C)

theorem isLocalization (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    IsLocalization (marked C) (quasiUnit C) :=
  (extension_test C).localization

abbrev markedFunctors (C : Relative.{1,0}) (T : SSet.{1}) :=
  inverting (marked C) T

def restrictQuasi (C : Relative.{1,0}) [(weak C).IsMultiplicative] (T : SSet.{1}) :
    diagrams (quasi C) T ⟶ markedFunctors C T :=
  Joyal.Marked.restrict (extension_test C).arrows T

theorem restrictQuasi_fac (C : Relative.{1,0}) [(weak C).IsMultiplicative] (T : SSet.{1}) :
    restrictQuasi C T ≫ Joyal.Marked.inclusion (marked C) T =
      (MonoidalClosed.pre (quasiUnit C)).app T := rfl

theorem universalQuasi (C : Relative.{1,0}) [(weak C).IsMultiplicative]
    (T : SSet.{1}) [T.Quasicategory] : Categorical (restrictQuasi C T) :=
  (isLocalization C).universal T

theorem sectionQuasi (C : Relative.{1,0}) [(weak C).IsMultiplicative]
    (T : SSet.{1}) [T.Quasicategory] :
    ∃ s, s ≫ restrictQuasi C T = 𝟙 _ ∧ Pair (restrictQuasi C T) s :=
  (extension_test C).section_pair T

theorem extends_quasi [T.Quasicategory] (f : original C ⟶ T) :
    Joyal.Marked.Inverts (marked C) f ↔ ∃ g : quasi C ⟶ T, quasiUnit C ≫ g = f := by
  refine ⟨(extension_test C).extend f,?_⟩
  rintro ⟨g,rfl⟩
  exact (isLocalization C).arrows.post g

theorem unique_quasi [T.Quasicategory] {f g : quasi C ⟶ T}
    (e : quasiUnit C ≫ f = quasiUnit C ≫ g) : Related f g :=
  (extension_test C).unique e

end
end WeakUnits.Geometry.Localization
