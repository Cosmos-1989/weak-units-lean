module
public import Geometry.PositiveParameterLifting

@[expose] public section

/-! # Lemma 12.2 on the ordinary unaugmented site with derived globe tests -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open PureSite
variable {x : Pos W} {A : Part (yo (C := Augmented.cat W) (some x))}
open Diagrams.Families (tensorValue tensorMap)
variable {F G T : PositiveDiagram W} {K L : SSet.{0}}

theorem inclusion_mono (P : Subfunctor (CategoryTheory.yoneda.obj x)) :
    Mono (actualInclusion P) :=
  (NatTrans.mono_iff_mono_app _).mpr fun _ =>
    (NatTrans.mono_iff_mono_app _).mpr fun _ =>
      (mono_iff_injective _).mpr Subtype.val_injective

theorem binary_trivial (i : Fin d) (F : PositiveDiagram (PureSite.arrows d))
    (h : Injective F) (s : Right.pureSegal F) :
    Small.Trivial (restrictTo (top (Concrete.domain i)) F) :=
  (Small.trivial_iff _).mpr
    ((exact_mapping _).mpr (Binary.core_extension i ((pure_test _ h).mp s))).select_trivial

theorem binary_local (i : Fin d) (F : PositiveDiagram (PureSite.arrows d))
    (h : Injective F) (s : Right.pureSegal F) :
    Local (actualInclusion (regionAt i)) F :=
  local_of_trivial (Concrete.domain i) (binary_trivial i F h s)

theorem lemma_12_2 (i : Fin d) :
    Mono (actualInclusion (regionAt i)) ∧
    ∀ F : PositiveDiagram (PureSite.arrows d), Right.pureSegal F →
      Local (actualInclusion (regionAt i)) ((resolve _).obj F) := by
  refine ⟨inclusion_mono _,fun F s => ?_⟩
  exact binary_local i _ (resolved F) ((resolved_test F).mp s)

end Inert
end
end WeakUnits.Geometry.Sites
