module
public import WeakUnits.ActiveFibre
public import WeakUnits.PastingCriterion

@[expose] public section

/-! # The highest nontrivial coordinate of the label weight

An active map preserves all counts. After splitting off degeneracies,
a nonactive restriction of a reduced label strictly lowers the weight.
The zero locus of the highest count therefore gives a subpresheaf.
-/
namespace WeakUnits.Theta
open Site Collapse CutMaps
variable {n : Nat} {X : SetPre (theta n)}

structure Grade (X : SetPre (theta n)) where
  wt : ∀ {x}, X.obj x → Weight
  leading : Weight → Nat
  mono : ∀ {x y} (s : X.obj x) (t : X.obj y),
    (wt s).lt (wt t) → leading (wt s) ≤ leading (wt t)
  same : ∀ {x y} (f : (theta n).hom x y) (s : X.obj y),
    (Support.thetaSystem n).active f → wt (X.res f s) = wt s
  inert : ∀ {x y} (f : (theta n).hom x y) (s : X.obj y),
    Nondegenerate (Support.thetaSystem n) X s → (Support.thetaSystem n).inert f →
    (Support.thetaSystem n).size x < (Support.thetaSystem n).size y →
      (wt (X.res f s)).lt (wt s)

namespace Grade
variable (G : Grade X)

def count {x} (s : X.obj x) := G.leading (G.wt s)

theorem principal {x} (s : X.obj x) : G.wt (total (X := X) s) = G.wt s :=
  G.same _ _ ((topGlobe n).active x)

theorem full_count {x} (s : X.obj x) : G.count (total (X := X) s) = G.count s :=
  congrArg G.leading (G.principal s)

theorem decrease {x y} (f : (theta n).hom x y) (s : X.obj y)
    (h : Nondegenerate (Support.thetaSystem n) X s) (k : ¬ (Support.thetaSystem n).active f) :
    (G.wt (X.res f s)).lt (G.wt s) := by
  let S := Support.thetaSystem n
  obtain ⟨z,a,b,ha,hb,rfl⟩ := S.factor f
  have ne : S.size z ≠ S.size y := fun e => k ((S.active_iff _).2
    ((congrArg S.size (S.image_factor ha hb).1).trans e))
  rw [← X.comp,G.same _ _ ha]
  exact G.inert b s h hb (Nat.lt_of_le_of_ne (S.le hb) ne)

theorem le {x y} (f : (theta n).hom x y) (s : X.obj y) : G.count (X.res f s) ≤ G.count s := by
  obtain ⟨z,p,b,hp,hb,rfl⟩ := decompose (S := Support.thetaSystem n) (X := X) s
  unfold count
  rw [X.comp,G.same _ _ (active_of_split _ hp)]
  by_cases u : (Support.thetaSystem n).active ((theta n).mul f p)
  · rw [G.same _ _ u]
    exact Nat.le_refl _
  exact G.mono _ _ (G.decrease _ _ hb u)

def lower : Part X where
  has s := G.count s = 0
  stable f _ h := Nat.eq_zero_of_le_zero (Nat.le_trans (G.le f _) (Nat.le_of_eq h))

theorem detects {x} (s : X.obj x) (h : G.lower.has (total (X := X) s)) : G.lower.has s :=
  (G.full_count s).symm.trans h

noncomputable def weights {A : Part X} (h : ∀ {x} (s : X.obj x), A.has (total (X := X) s) → A.has s) :
    Weights A where
  detect := h
  count := G.wt
  decrease f s _ nd a b _ := by
    rw [G.principal,G.principal]
    exact G.inert f s nd a b

noncomputable def generatorWeights {I : Type} {z} (D : Generators (Support.thetaSystem n) G.lower I z)
    (unique : ∀ {x} (s : X.obj x), ¬ G.lower.has s → Nondegenerate (Support.thetaSystem n) X s →
      ∀ i, total (X := X) s = total (X := X) (D.label i) → (Support.thetaSystem n).globe x) :
    Weights D.generated :=
  G.weights (D.detects G.detects unique)

end Grade

/-- The actual categories of proper presentations suffice. The identification
with a particular model can be made before or after proving contractibility. -/
theorem Weights.fibre_test {A : Part X} (W : Weights A)
    (rig : ∀ r, Fibre.Rigid X r)
    (pres : ∀ {x} (s : X.obj x), Nondegenerate (Support.thetaSystem n) X s →
      Preserves (X := X) (Support.thetaSystem n) s)
    (model : ∀ r, ¬ A.has r → ∃ I, Nonempty (OrderIso I (Fibre.proper X r)) ∧
      Join.Conical I ∧ Nonempty (Join.FiniteOrder I))
    {T : Pre (theta n)} (fib : Descent.Injective T) (ret : LiftsRetracts T)
    (seg : (Support.thetaSystem n).Segal T) : Exact T A (full X) := by
  apply W.principal.grading.exhaust
  intro w
  apply (W.principal.grading.cells w).exact
  intro r
  change Exact T (W.principal.grading.old r.val) (full _)
  by_cases h : A.has r.val
  · rw [W.absent h]
    exact Exact.refl _ _
  obtain ⟨I,⟨F⟩,c,⟨ord⟩⟩ := model r.val h
  let D := Fibre.model W h (rig _) (fun p => pres _ p.nd) F
  exact (D.presentation W h ord).exact (thetaClosed n) c fib (cylinders_of_retracts ret) seg

end WeakUnits.Theta
