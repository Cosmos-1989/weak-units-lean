module
public import Geometry.RecoverPresentation
public import Geometry.CategoricalCancellation
public import Geometry.UniversalComparison

@[expose] public section

/-! # Equivalence of the two universal properties and comparison tests on arbitrary relative functors -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

open MonoidalClosed
open Joyal.Marked (square_iff on_ho)
open SSet (mapHomotopyCategory)
open Ho (horizontal horizontalMap)
open Tamsamani (Space Hom)

def presentedUnit {A : Space.{1} 1} (i : Hom (MG.ordinary C) A) : original C ⟶ horizontal A :=
  (originalIso C).hom ≫ horizontalMap i

omit [(weak C).IsMultiplicative] in
theorem presentation_iff {A : Space.{1} 1} (h : MG.Ids C) (d : CSS.Complete A)
    (i : Hom (MG.ordinary C) A) :
    MG.Presents i ↔ IsLocalization (marked C) (presentedUnit i) := by
  refine ⟨fun u => (Rectangular.via_iso h d (originalIso C) u.arrows).mp u,?_⟩
  intro l
  have q : Joyal.Marked.Inverts (MG.marks C) (horizontalMap i) :=
    (Joyal.Marked.inverts_iso (originalIso C)).mp l.arrows
  exact (Rectangular.via_iso h d (originalIso C) ((Rectangular.raw_inverts_iff d).mpr q)).mpr l

theorem equivalent_iff (F : RelFun C D) : MG.Equivalence F ↔ Categorical (inducedQuasi F) :=
  (MG.standard F (identities C) (identities D)).symm.trans
    (Rectangular.invertible_iff (CSS.isComplete C) (CSS.isComplete D) (CSS.induced F))

theorem pullback_iff (F : RelFun C D) (T : SSet.{1}) [T.Quasicategory] :
    Categorical (markedPull F T) ↔ Categorical ((pre (inducedQuasi F)).app T) :=
  square_iff (universalQuasi D T) (universalQuasi C T) (marked_square F T)

theorem all_targets_iff (F : RelFun C D) :
    MG.Equivalence F ↔ ∀ (T : SSet.{1}) [T.Quasicategory], Categorical (markedPull F T) := by
  rw [equivalent_iff]
  let _ := isQuasi C
  let _ := isQuasi D
  constructor
  · intro h T _
    exact (pullback_iff F T).mpr (h.onTargets T)
  intro d T _
  exact on_ho ((pullback_iff F T).mp (d T))

theorem homotopy_tests_iff (F : RelFun C D) :
    MG.Equivalence F ↔ ∀ (T : SSet.{1}) [T.Quasicategory],
      (mapHomotopyCategory (markedPull F T)).IsEquivalence := by
  constructor
  · intro h T _
    let _ := Joyal.Marked.quasi (marked C) T
    let _ := Joyal.Marked.quasi (marked D) T
    exact on_ho ((all_targets_iff F).mp h T)
  intro k
  apply (equivalent_iff F).mpr
  intro T _
  let _ := Joyal.Marked.quasi (marked C) T
  let _ := Joyal.Marked.quasi (marked D) T
  have := k T
  have := on_ho (universalQuasi D T)
  have := on_ho (universalQuasi C T)
  have d := congrArg mapHomotopyCategory (marked_square F T)
  rw [SimplicialHo.map_comp,SimplicialHo.map_comp] at d
  have e : (mapHomotopyCategory ((pre (inducedQuasi F)).app T) ⋙
      mapHomotopyCategory (restrictQuasi C T)).IsEquivalence := by
    rw [← d]
    infer_instance
  exact Functor.isEquivalence_of_comp_right _ (mapHomotopyCategory (restrictQuasi C T))

end
end WeakUnits.Geometry.Localization
