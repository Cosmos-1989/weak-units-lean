module
public import WeakUnits.RestrictedCoreTests
public import WeakUnits.UniversalPairTest

@[expose] public section

/-! # The free lower nerve and the Segal equivalence from its generators -/

namespace WeakUnits.Theta
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {z : C.Obj} {n : Nat}

namespace Strings.Representable

variable {z : (theta (n+1)).Obj} {N : SetPre (theta n)} {T : Pre (theta n)}

abbrev lowShape (z : (theta (n+1)).Obj) :=
  (yo (C := theta (n+1)) z).pull (Reduction.top n).i

abbrev generators (z : (theta (n+1)).Obj) : Part (lowShape z) :=
  ((Support.thetaSystem (n+1)).core z).pull (Reduction.top n).i

theorem unique_lower (z : (theta (n+1)).Obj) (k : StrictSegal (Support.thetaSystem n) N) :
    UniqueOn N (generators z) (full _) := by
  apply (thetaBasis n).lower_unique (Reduction.inclusion n) (top _)
  rw [Basis.whole_part]
  exact (height (n+1)).sk_strict (Reduction.strict_nerve k) z

theorem segal_lower (z : (theta (n+1)).Obj) (k : SegalFibrant (Support.thetaSystem n) T) :
    Exact T (generators z) (full _) := by
  apply ((thetaBasis n).lower_tests (Reduction.inclusion n) (top _)).mpr
  rw [Basis.whole_part]
  exact Reduction.lower_exact k z

theorem freely (z : (theta (n+1)).Obj) (s : PresentationByCategory N) :
    Function.Injective (fun p : NatMap (lowShape z) N => (generators z).embed.seq p) ∧
    Function.Surjective (fun p : NatMap (lowShape z) N => (generators z).embed.seq p) := by
  have k := unique_lower z s.strict
  constructor
  · intro p q e
    exact congrArg Label.flatten (k.one p.label q.label (congrArg NatMap.onPart e))
  intro p
  obtain ⟨q,h⟩ := k.onto p.onPart
  exact ⟨q.flatten,NatMap.ext fun v => Label.at_eq h v.val v.property⟩

theorem lower_fibration (z : (theta (n+1)).Obj)
    (k : SegalFibrant (Support.thetaSystem n) T) :
    Pasting.TrivialFibration (restrictMap T (top (generators z))) :=
  (exact_mapping _).mp (segal_lower z k)

end Strings.Representable

end
end WeakUnits.Theta
