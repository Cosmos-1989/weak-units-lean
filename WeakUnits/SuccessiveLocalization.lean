module
public import WeakUnits.EnrichedLocalization
public import WeakUnits.RecursiveLocalizationMap
public import WeakUnits.PrecomposePrescriptions

@[expose] public section

/-! # Realization on the localization of strict enrichments with the prescribed successive completions -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan Tamsamani Transfer
open Ordinary (Relative RelFun)
open Cells.Native.Globular (Display recursive)
open Realization (Pointwise)
noncomputable section
variable {n : Nat} {A B C : Category n}
abbrev presentations (n : Nat) := ∀ A : Category n, Display (built A)
abbrev successive (n : Nat) : presentations n := fun A => recursive (built A)
def realization (n : Nat) : RelFun (relative n) (truncated (n+1)).source :=
  (reverse n).follow (Globular.realization (n+1))

theorem equivalence : MG.Equivalence (realization 3) :=
  MG.Equivalence.comp (localized 3).swap.infinity Globular.theorem_1_2

variable (P : presentations n)

def value (A : Category n) : (truncated (n+1)).source.Obj :=
  ⟨(P A).obj,(P A).truncated_obj⟩

abbrev Lift (P : presentations n) :=
  MG.Vertices.Transport (realization n) (identities n) (MG.globular_ids (n+1))
    (Theory.model_laws (truncated (n+1)).contains) (value P)
    (fun A => (P A).compare) (fun A => (P A).weak)

def lift : Lift P := Classical.choice (MG.Vertices.exists_transport _ _ _ _ _ _ _)

variable {P} (T : Lift P)

theorem on_source :
    Homotopic ((MG.localize (identities n)).comp T.sent)
      ((MG.onOrdinary (realization n)).comp (MG.localize (MG.globular_ids (n+1)))) :=
  T.compatible.symm.pre _

theorem on_objects (A : Category n) :
    T.sent.app (MG.objectOf (identities n) A) = MG.objectOf (MG.globular_ids (n+1)) (value P A) :=
  T.on_objects A

theorem theorem_1_2 {P : presentations 3} (T : Lift P) :
    Invertible T.sent ∧ MG.DK T.sent ∧
      (∀ A : Category 3, T.sent.app (MG.objectOf (identities 3) A) =
        MG.objectOf (MG.globular_ids 4) (value P A)) ∧
      (∀ A B : Category 3, Invertible (T.action A B)) ∧
      ∀ {m : Nat} (x : Fin (m+1) → Category 3), Invertible (T.strings x) ∧
        ∀ T' : Lift P, Homotopic (T.strings x) (T'.strings x) :=
  ⟨T.invertible equivalence,T.dk equivalence,T.on_objects,T.mapping equivalence,
    fun x => ⟨T.tuple_test equivalence x,fun T' => T.independent T' x⟩⟩

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
