module
public import WeakUnits.ProperBarTheorem
public import WeakUnits.PastingAfterReflection

@[expose] public section

/-! # Local comparisons for the vertical and horizontal arrows of the proper-face square -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

open Positive
open Pasting (HEquiv TrivialFibration)

theorem injective_objects (ng : ¬ S.globe z) (x : C.Obj) :
    Function.Injective (extendFace ng x).obj := by
  rintro ⟨p,a⟩ ⟨q,b⟩ h
  have e : p = q := congrArg Sigma.fst h
  subst q
  have u := eq_of_heq (Sigma.mk.inj h).2
  have v := congrArg Subtype.val u
  exact congrArg (Sigma.mk p) (Subtype.ext v)

theorem bar_mono (ng : ¬ S.globe z) : SmallObject.Mono (barMap ng) := by
  intro x n p q e
  have h (i : Nat) (a : i ≤ n) : p.obj i a = q.obj i a :=
    injective_objects ng x (congrArg (fun r : Bar.String (elements (allFaces S z) x) n =>
      r.obj i a) e)
  apply Bar.String.ext h
  intro i j a b
  have unique {i j i' j' : (elements (faceCores ng) x).Obj}
      (a : i = i') (b : j = j') (f : (elements (faceCores ng) x).Hom i j)
      (g : (elements (faceCores ng) x).Hom i' j') : HEq f g := by
    subst i' j'
    exact heq_of_eq (Subtype.ext (thin f.val g.val))
  exact unique (h _ _) (h _ _) _ _

variable {n : Nat} {t : (theta n).Obj}

theorem tested (h : ¬ (thetaSystem n).globe t) :
    NerveStep.LocalComparison ((thetaSystem n).proper t).embed.const :=
  ⟨fun _ _ _ _ e => Subtype.ext e,fun _ k =>
    ⟨lemma_5_1 h k,TrivialFibration.contracts (lemma_5_1 h k)⟩,segal h,completed h⟩

theorem bar_tested (h : ¬ (thetaSystem n).globe t) :
    NerveStep.LocalComparison (barMap h) :=
  ⟨bar_mono h,fun _ k => ⟨on_bar h k,TrivialFibration.contracts (on_bar h k)⟩,
    (Entire.Segal.detects _ _).mp fun _ k => HEquiv.of_trivial (on_bar h k),
    (Realization.Completion.detects _).mp fun _ k => HEquiv.of_trivial (on_bar h k.fibrant)⟩

end Boundary
end
end WeakUnits.Theta.Support
