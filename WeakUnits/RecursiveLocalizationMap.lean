module
public import WeakUnits.PrescribedLocalization

@[expose] public section

/-! # The map on complete localizations with the prescribed recursive realization at every object -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {n : Nat} {A B D : Model n}
namespace Realized

abbrev Chosen (n : Nat) := ∀ A : Model n, Display A
abbrev recursiveTargets (n : Nat) : Chosen n := recursive

variable (P : Chosen n)

def target (A : Model n) : (truncated n).source.Obj :=
  ⟨(P A).obj,(P A).truncated_obj⟩

abbrev Lift (P : Chosen n) :=
  MG.Vertices.Transport (realization n) (identities n) (MG.globular_ids n)
    (Theory.model_laws (truncated n).contains) (target P)
    (fun A => (P A).compare) (fun A => (P A).weak)

def lift : Lift P := Classical.choice (MG.Vertices.exists_transport _ _ _ _ _ _ _)

abbrev send := (lift P).sent

theorem on_objects (A : Model n) :
    (send P).app (MG.objectOf (identities n) A) = MG.objectOf (MG.globular_ids n) (target P A) :=
  (lift P).on_objects A

theorem on_source :
    Homotopic ((MG.localize (identities n)).comp (send P))
      ((MG.onOrdinary (realization n)).comp (MG.localize (MG.globular_ids n))) :=
  (lift P).compatible.symm.pre _

theorem equivalence (P : Chosen 4) : Invertible (send P) :=
  (lift P).invertible theorem_1_2

theorem fully_faithful (P : Chosen 4) : MG.DK (send P) :=
  (lift P).dk theorem_1_2

theorem fixed_homs (P : Chosen 4) (A B : Model 4) :
    Invertible ((lift P).action A B) :=
  (lift P).mapping theorem_1_2 A B

end Realized
end
end WeakUnits.Cells.Native.Globular
