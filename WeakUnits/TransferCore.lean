module
public import WeakUnits.CoreComparisonSquare

@[expose] public section

/-! # Segal locality after positive restriction and fibrant replacement -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {U : Subsite W}
  (r : Closed S U) (pt : S.globe C.pt) (all : ∀ x, S.globe x → U.mem x)
  {X : Pre C} {Y : Pre (allowed U)}
open Pasting (simplex PartialMap SimpIso)
variable (z : Shape U)


theorem compare_equiv (h : SegalFibrant S X) (k : InjectiveFibrant Y)
    (u : Transform (cut U X) Y) (e : ∀ t, HEquiv (u.val (coord U t))) :
    HEquiv (innerMap r pt all z Y) := by
  apply HEquiv.cancel_left (e z)
  rw [comparison]
  exact HEquiv.comp
    (((HEquiv.of_iso (represent z.val X)).comp
      (HEquiv.of_trivial (h.core z.val))).comp (HEquiv.of_iso (ordinaryCore pt z.val X)))
    (Mor.out_equiv (a := track r pt all u) (fun _ => e _) (outer_fibrant pt h.injective)
      (inner_fibrant r pt all k) _)

include pt all in
/-- Only the genuine shapes enter the objectwise equivalence hypothesis. -/
theorem transfer (h : SegalFibrant S X) (k : InjectiveFibrant Y)
    (u : Transform (cut U X) Y) (e : ∀ t, HEquiv (u.val (coord U t))) :
    SegalFibrant (system r) Y := by
  refine ⟨k,?_⟩
  intro x
  cases x with
  | none =>
    have a : (system r).core none = full (yo (C := allowed U) none) :=
      Part.ext fun {b} f => ⟨fun _ => trivial,fun _ =>
        (system r).subglobe ((system r).spec (x := b) (z := none) f).2.1 (show (system r).globe none from trivial)⟩
    apply (exact_mapping _).mp
    rw [a]
    exact Exact.refl _ _
  | some x =>
    refine Pasting.KanFibration.of_equivalence (fun i w =>
      (Mapping.lifts _ _ i).mpr (Cross.lift k _ i w)) ?_
    exact HEquiv.cancel_left (HEquiv.of_iso (represent (coord U x) Y))
      (HEquiv.cancel_right (HEquiv.of_iso (pureCore r pt all x Y))
        (compare_equiv r pt all x h k u e))


end Augmented
end
end WeakUnits.Theta.Positive
