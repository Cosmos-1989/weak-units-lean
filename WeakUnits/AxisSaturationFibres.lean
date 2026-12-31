module
public import WeakUnits.FibreSegalCores

@[expose] public section

/-! # Identity components in a family of horizontal axes -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary Collapse.Wreath
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
open Rect.Prolong.Full (axis sample identityAt side AxisComplete axis_identity axis_iff)
open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (fibre_image inject_fibres)
variable {C : Cat} {W : Wide C} {S : Support C} {X : Pre (wreath C)}
    {A : Boundary (restrict W.step X) Z}
theorem one_over (d : A.Good S.wreathSystem) :
    (one X).thenMap (A.proj (susp C.pt)) = A.proj (pt C) :=
  Map.ext (d.allMaps ((wreath C).last (susp C.pt)))

theorem dom_over (d : A.Good S.wreathSystem) :
    (dom X).thenMap (A.proj (pt C)) = A.proj (susp C.pt) :=
  Map.ext (d.allMaps (Strings.source C.pt))

theorem saturation_iff (d : A.Good S.wreathSystem) (k : KanObject Z) :
    HEquiv (inject (identityAt (sample X))) ↔
      ∀ z, HEquiv (inject (identityAt (sample (fixed d z)))) := by
  have e (T : Pre (wreath C)) :
      HEquiv (inject (identityAt (sample T))) ↔ HEquiv (inject (one T)) :=
    iff_of_eq (congrArg (fun f : Map (ob T) (arr T) => HEquiv (inject f)) (axis_identity T))
  refine (e X).trans ((Iff.trans ?_ (forall_congr' (fun z => (e (fixed d z)).symm))))
  exact inject_fibres (one_over d) (dom_over d) (Map.ext dom_one)
    (d.kan _) (d.kan _) k

theorem identity_iff (d : A.Good S.wreathSystem) (z : Z.obj 0)
    (t : (arr (fixed d z)).obj m) :
    (identityAt (sample X)).saturation.has t.val ↔
      (identityAt (sample (fixed d z))).saturation.has t := by
  simp only [axis_identity]
  exact fibre_image (one_over d) (dom_over d) (Map.ext dom_one) (d.kan _) t

end
end WeakUnits.Theta.Positive.Outer.Axes
