module
public import Geometry.InjectiveRightProper
public import Geometry.HomotopyPushouts

@[expose] public section

/-! # Left properness of every presented model and right properness before localization -/
namespace WeakUnits.Geometry.Sites.Evaluation
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Presented (fibrantDiagrams)
noncomputable section
local instance modelForPresheafProperness : ModelCategory SSet.{0} := KanQuillen.model
variable {I : Theta.Cat} {A B E D : Full I} {X Y : SSet.{0}}

theorem push_weak (P : Presented I) {i : A ⟶ B} {j : A ⟶ D} {f : B ⟶ E} {g : D ⟶ E}
    (w : IsPushout i j f g) (m : Mono i) (h : P.tested j) : P.tested f := by
  intro T k
  have r : Fibrant T :=
    (Sites.fibrant_iff _).mpr (P.theory.fibrant ((P.agrees.objects _).mp k))
  exact KanQuillen.pullback_weak (h T k) (pre_fibration m r) (mapping_square w T).flip

theorem left_proper (P : Presented I) {i : A ⟶ B} {j : A ⟶ D} {f : B ⟶ E} {g : D ⟶ E}
    (w : IsPushout i j f g) : letI := Recognition.model P
    Cofibration i → WeakEquivalence j → WeakEquivalence f :=
  fun h k => (Recognition.equivalences P f).mpr
    (push_weak P w ((Recognition.left P i).mp h) ((Recognition.equivalences P j).mp k))

theorem proper (I : Theta.Cat) : letI := Recognition.model (fibrantDiagrams I)
    (∀ {A B C D : Full I} {i : A ⟶ B} {j : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D},
      IsPushout i j f g → Cofibration i → WeakEquivalence j → WeakEquivalence f) ∧
    (∀ {A B C D : Full I} {i : A ⟶ B} {j : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D},
      IsPullback i j f g → Fibration g → WeakEquivalence f → WeakEquivalence j) :=
  ⟨fun w => left_proper _ w,fun w => injective w⟩

end
end WeakUnits.Geometry.Sites.Evaluation
