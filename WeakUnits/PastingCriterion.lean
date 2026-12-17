module
public import WeakUnits.SubdivisionModel

@[expose] public section

/-!
# The subdivision criterion for pasting on Θₙ

The five constructors are the cases of the subdivision argument. The
conclusion is the relative mapping test for the generator attachment
over the lower skeleton. The theorem is conditional on the combinatorial
description of the nerve. In particular it does not construct the nerve
of a free positive computad.
-/
namespace WeakUnits.Join
open CutMaps (Thin)

/-- The models use actual chains of cuts, with restriction along slots.
The upper events in a two-stage diagram may have any order. -/
inductive Pattern : Thin → Prop where
  | path (m : Nat) : Pattern (horizontal m)
  | comparable {E : Type} {I : Thin} (T : Slots E I) (R : E → E → Prop)
      (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
      (fin : Listed E) (pair : ∃ x y, R x y) (ord : FiniteOrder I)
      (slots : ∀ i, Listed (T.J i)) : Pattern (T.diagram R).groth
  | horizontalBase {E : Type} {m : Nat} (T : Slots E (horizontal m)) (R : E → E → Prop)
      (fin : Listed E) (slots : ∀ i, Listed (T.J i)) : Pattern (T.diagram R).groth
  | overHorizontal {E F : Type} {m : Nat} (T : Slots E (horizontal m)) (R : E → E → Prop)
      (fin : Listed E) (slots : ∀ i, Listed (T.J i))
      (U : Slots F (T.diagram R).groth) (Q : F → F → Prop)
      (upper : Listed F) (s : ∀ i, Listed (U.J i)) : Pattern (U.diagram Q).groth
  | overComparable {E F : Type} {I : Thin} (T : Slots E I) (R : E → E → Prop)
      (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
      (fin : Listed E) (pair : ∃ x y, R x y) (ord : FiniteOrder I)
      (slots : ∀ i, Listed (T.J i)) (U : Slots F (T.diagram R).groth) (Q : F → F → Prop)
      (upper : Listed F) (s : ∀ i, Listed (U.J i)) : Pattern (U.diagram Q).groth

theorem Pattern.ranked {I : Thin} (p : Pattern I) :
    Conical I ∧ Nonempty (FiniteOrder I) := by
  cases p with
  | path m => exact horizontal_ranked m
  | comparable t r a b c d e f => exact t.comparable_ranked r a b c d e f
  | horizontalBase t r a b => exact t.horizontal_ranked r a b
  | overHorizontal t r a b u q c d => exact t.iterated_horizontal_ranked r a b u q c d
  | overComparable t r a b c d e f u q g h =>
    exact t.iterated_comparable_ranked r a b c d e f u q g h

end WeakUnits.Join

namespace WeakUnits.Theta
open Site Collapse
open CutMaps (Thin)
variable {n : Nat} {X : SetPre (theta n)} {A : Part X}

/-- Only nongenerating principal arrows outside the lower skeleton
require subdivision data. -/
def Classified (A : Part X) : Prop := ∀ r : X.obj (topGlobe n).obj, ¬ A.has r →
  ∃ I : Thin, Join.Pattern I ∧ Nonempty (Subdivisions A r I)

theorem Weights.test (W : Weights A) (models : Classified A) {T : Pre (theta n)}
    (fib : Descent.Injective T) (ret : LiftsRetracts T) (seg : (Support.thetaSystem n).Segal T) :
    Exact T A (full X) := by
  apply W.principal.grading.exhaust
  intro w
  apply (W.principal.grading.cells w).exact
  intro r
  change Exact T (W.principal.grading.old r.val) (full _)
  by_cases h : A.has r.val
  · rw [W.absent h]
    exact Exact.refl _ _
  obtain ⟨I,pattern,⟨D⟩⟩ := models r.val h
  obtain ⟨c,⟨ord⟩⟩ := pattern.ranked
  exact (D.presentation W h ord).exact (thetaClosed n) c fib (cylinders_of_retracts ret) seg

namespace Generators
variable {L : Part X} {J : Type} {z} (D : Generators (Support.thetaSystem n) L J z)

/-- The only principal arrows admitted from outside the lower skeleton
are the actual generators. A nondegenerate label over a generator has
globular shape. -/
theorem detects (low : ∀ {x} (s : X.obj x), L.has (total (X := X) s) → L.has s)
    (atomic : ∀ {x} (s : X.obj x), ¬ L.has s → Nondegenerate (Support.thetaSystem n) X s →
      ∀ i, total (X := X) s = total (X := X) (D.label i) → (Support.thetaSystem n).globe x)
    {x} (s : X.obj x) (h : D.generated.has (total (X := X) s)) : D.generated.has s := by
  by_cases base : L.has (total (X := X) s)
  · exact .inl (low s base)
  obtain ⟨i,f,e⟩ := h.resolve_left base
  have a : (Support.thetaSystem n).active f :=
    Classical.byContradiction fun u => base (e ▸ D.boundary i f u)
  obtain ⟨y,p,b,hp,hb,rfl⟩ := decompose (S := Support.thetaSystem n) (X := X) s
  have eb : total (X := X) b = total (X := X) (D.label i) :=
    (total_active (X := X) b (active_of_split _ hp)).symm.trans
      (e.symm.trans (congrArg (fun d => X.res d (D.label i))
        (thetaGlobeActiveEq n (topGlobe n).globe a ((topGlobe n).active z))))
  have out : ¬ L.has b := fun v => base (L.stable _ (L.stable p v))
  obtain ⟨rfl,k⟩ := total_globe (atomic b out hb i eb) D.globe hb (D.nd i) eb
  cases eq_of_heq k
  exact .inr ⟨i,p,rfl⟩

/-- Monic pushout and the relative Segal test. The first conjunct gives
the universal property inside X. The second tests its inclusion in X. -/
theorem pasting (W : Weights D.generated) (models : Classified D.generated)
    {T : Pre (theta n)} (fib : Descent.Injective T) (ret : LiftsRetracts T)
    (seg : (Support.thetaSystem n).Segal T) :
    (∀ {K : SetPre (theta n)} (a : Label L K) (b : ∀ _ : J, Label (full (yo z)) K),
      (D.attach (thetaClosed n) (thetaGlobeSplit n)).Agrees a b →
        ∃ l : Label D.generated K, (D.attach (thetaClosed n) (thetaGlobeSplit n)).Extends a b l ∧
          ∀ l', (D.attach (thetaClosed n) (thetaGlobeSplit n)).Extends a b l' → l' = l) ∧
    Exact T D.generated (full X) :=
  ⟨fun a b h => D.pushout (thetaClosed n) (thetaGlobeSplit n) a b h,
    W.test models fib ret seg⟩

end Generators
end WeakUnits.Theta
