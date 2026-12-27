module
public import WeakUnits.CompositeTests

@[expose] public section

/-! # Ordinary localization and simplicial test equivalences for both presentations -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section


variable {C : Relative.{1,0}}
namespace SmallTests
open CutMaps (Thin)
open Rezk (Grid Table Spans Transformation WeakLaws NaturalChain)
open Rezk.NerveTest (postcompose)
variable {J K : Thin}
open Rect.Multi (truncated four realizeFour chooseFour split_four four_laws)
open Tamsamani.Coordinates.Completion (toTam fromTam strict_composite tamsamani_section sets_laws)
open Tamsamani (pcMap)
open Rezk (nerveMap level)

theorem folded_chain :
    NaturalChain (realizationFunctor.follow sectionFunctor) (realizeFour.follow chooseFour) :=
  (truncated 4).source_chain.whisker realizationFunctor sectionFunctor

theorem tam_chain :
    NaturalChain (realizationFunctor.follow sectionFunctor) (toTam.follow fromTam) :=
  .join folded_chain strict_composite

theorem folded : Ordinary.Equivalence realizeFour.induced :=
  ordinary_plus _ _ folded_chain split_four

theorem tamsamani : Ordinary.Equivalence toTam.induced :=
  ordinary_plus _ _ tam_chain tamsamani_section

theorem folded_tests (J : Thin) (k : Nat) :
    Function.Injective (postcompose realizeFour withHoms_laws four_laws J k) ∧
    Function.Surjective (postcompose realizeFour withHoms_laws four_laws J k) :=
  tests_plus _ _ folded_chain split_four four_laws J k

theorem tam_tests (J : Thin) (k : Nat) :
    Function.Injective (postcompose toTam withHoms_laws (sets_laws 4) J k) ∧
    Function.Surjective (postcompose toTam withHoms_laws (sets_laws 4) J k) :=
  tests_plus _ _ tam_chain tamsamani_section (sets_laws 4) J k

theorem folded_components (k : Nat) :
    Function.Injective (pcMap (nerveMap realizeFour) (level k)) ∧
    Function.Surjective (pcMap (nerveMap realizeFour) (level k)) :=
  components_plus _ _ folded_chain split_four four_laws k

theorem tam_components (k : Nat) :
    Function.Injective (pcMap (nerveMap toTam) (level k)) ∧
    Function.Surjective (pcMap (nerveMap toTam) (level k)) :=
  components_plus _ _ tam_chain tamsamani_section (sets_laws 4) k

end SmallTests

end
end WeakUnits.Theta.Indexed
