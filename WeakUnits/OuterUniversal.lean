module
public import WeakUnits.RightMapping
public import WeakUnits.OuterReindexing

@[expose] public section

/-! # Restriction against a folded test along the outer completion unit -/

namespace WeakUnits.Theta
open Site
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
variable {C D : Cat} {X Y Z : Pre C} {T : Pre D}
namespace Positive
noncomputable section
open SmallObject
variable {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect.Multi
variable {n : Nat} {R S U : Pre (product (n+1))}

theorem row_universal (X : Pre C) {T : Pre C} (k : InjectiveFibrant T) :
    TrivialFibration ((Row.replace X).into T) :=
  (Pasting.KanFibration.trivial_iff (Entire.kan (Row.replace_mono X) k)).mpr
    (Entire.into_equiv (Row.replace_equiv _) k)

theorem replacement_universal (X : Pre C) {T : Pre C} (k : InjectiveFibrant T) :
    TrivialFibration ((Replacement.unit X).into T) :=
  Entire.Fill.universal (Replacement.tests C) X k (fun i => nomatch i)

namespace OuterStep

theorem mono (R : Pre (product (n+1))) : Mono (η R) := by
  intro x m s t e
  have p : Mono (grow R) := fun x => Realization.Completion.mono _ ((rho (n+1)).obj x)
  exact Cobase.mono _ (comparison R) p x m
    (Entire.Fill.mono _ (bridge R) x m e)

theorem restriction (R : Pre (product (n+1))) (k : Fold (n+1) U) :
    TrivialFibration ((grow R).into U) :=
  (rho (n+1)).pulled (Realization.Completion.unit (raw R))
    (Realization.Completion.universal _ k.extend)

/-- The test only needs the target to be folded. The input may be
an arbitrary diagram, including one with incomplete inner rows. -/
theorem universal (R : Pre (product (n+1))) (k : Fold (n+1) U) :
    TrivialFibration ((η R).into U) :=
  Pasting.TrivialFibration.seq (replacement_universal (bridge R) k.injective)
    ((Cobase.pushout (grow R) (comparison R)).enriched (restriction R k))

end OuterStep

end Rect.Multi
end
end Positive
end WeakUnits.Theta
