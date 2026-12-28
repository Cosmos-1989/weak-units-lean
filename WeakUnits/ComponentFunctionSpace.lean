module
public import WeakUnits.DiscreteFunctionComplex
public import WeakUnits.DiscreteKan
public import WeakUnits.KanEquivalence

@[expose] public section

/-! # A trivial fibration of mapping spaces over functions on components -/

namespace WeakUnits.Pasting
open Theta.DiscreteTarget (point bare)
open Fillers (terminate basepoint)
open Skeleta
noncomputable section
variable {K L X Y : Simp} {n : Nat}

theorem Truncated.kan_object (h : Truncated X) : KanObject X :=
  KanFibration.domain (TrivialFibration.kan h) (discrete_kan _)

namespace Functions

/-- The map from the whole function complex to the discrete diagram of
functions on components, defined independently of any truncation proof. -/
def classify (K X : Simp) : Map (functions K X) (discrete (K.components → X.components)) :=
  (post K X.quotient).thenMap (discreteIso K X.components).to

theorem classify_point (f : Map K X) : (classify K X).app (point f) = f.components := by
  funext c
  exact Quotient.inductionOn c fun x => X.quotient_zero (f.app x)

theorem classify_value (f : (functions K X).obj n) {m} (x : K.obj m) (i : Arrow m n) :
    (classify K X).app f (K.quotient.app x) = X.quotient.app (f.app (x,i)) :=
  value ((post K X.quotient).app f) x i

theorem classify_trivial (K : Simp) (h : Truncated X) :
    TrivialFibration (classify K X) := by
  apply (KanFibration.trivial_iff
    (KanObject.to_discrete (object h.kan_object) (classify K X))).mpr
  exact (post_equiv K (HEquiv.of_trivial h)).comp (HEquiv.of_iso _)

theorem mapping_truncated (K : Simp) (h : Truncated X) : Truncated (functions K X) :=
  TrivialFibration.truncated (classify_trivial K h)

theorem classify_natural (a : Map K L) (b : Map X Y) (f : (functions L X).obj n) :
    (classify K Y).app ((change a b).app f) =
      b.components ∘ (classify L X).app f ∘ a.components := by
  funext c
  obtain ⟨x,rfl⟩ := K.quotient_onto 0 c
  let t : Arrow 0 n := Arrow.pick 0
  have e := (classify_value f (a.app x) t).symm.trans
    (congrArg ((classify L X).app f) (a.quotient_natural x))
  exact (classify_value ((change a b).app f) x t).trans
    ((b.quotient_natural (f.app (a.app x,t))).trans (congrArg b.components e))

end Functions

end
end WeakUnits.Pasting
