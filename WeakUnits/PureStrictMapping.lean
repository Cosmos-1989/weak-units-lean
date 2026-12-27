module
public import WeakUnits.PureMapping
public import WeakUnits.EndCoefficients
public import WeakUnits.CommonReplacement

@[expose] public section

/-! # Strict positive labellings of a pure nerve in a fibrant replacement -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Map HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Ran
variable {Q R : Space W}

theorem after_out (P : Space W) (b : Mor Q R) :
    (b.out P).thenMap (asDerived P R) = (asDerived P Q).thenMap (into P b).induce := by
  apply Map.ext
  intro n f
  apply by_eval
  intro m p u t
  refine (eval_strict (identical W) (f.seq b) p u t).trans ?_
  exact (b.natural _ (p.hom 0 m (Nat.zero_le _) (Nat.le_refl _)).property _).symm.trans
    (congrArg (b.val _).app (eval_strict (identical W) f p u t).symm)

end Ran

namespace PureSite.Presents
variable {X : Pre (theta n)} {Z : Pre (siteCat n)} (u : Presents X Z)

abbrev proj (P : Space (site n)) : Map (P.maps (restrict (site n) X))
    ((P.pull (incl n)).maps (Augmented.forget Z)) :=
  (Ran.pullMap (incl n) P (restrict (site n) X)).thenMap
    ((Augmented.forgetMap u.compare).out (P.pull (incl n)))

/-- A strict mapping-space comparison with a fibrant pure target.
Derived pure density handles the restriction, and the comparison map
only has to be an equivalence at genuine shapes. -/
theorem mapping (k : SegalFibrant (Support.thetaSystem n) X) (P : Space (site n)) :
    HEquiv (u.proj P) := by
  let Q := restrict (site n) X
  let R := Augmented.forget Z
  let b : Mor (Q.pull (incl n)) R := Augmented.forgetMap u.compare
  have z : ∀ x, Pasting.KanObject (R.obj x) := fun x => object_kan u.fibrant _
  apply HEquiv.cancel_right (Ran.inclusion (P.pull (incl n)) (Augmented.forget_fibrant u.fibrant) z)
  change HEquiv ((Ran.pullMap (incl n) P Q).thenMap
    ((b.out (P.pull (incl n))).thenMap (Ran.asDerived _ R)))
  rw [Ran.after_out]
  have a := (Ran.inclusion P ((Forms.thetaForms n).restrict_fibrant k.injective)
    (object_kan k.injective)).comp (derived_pure P k)
  rw [Ran.after_inclusion,Ran.factors] at a
  exact a.comp (Ran.post_equiv (P.pull (incl n)) (b := b) u.equivalence
    (fun x => object_kan k.injective x.val) z)

end PureSite.Presents

end
end WeakUnits.Theta.Positive
