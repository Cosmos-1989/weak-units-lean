module
public import WeakUnits.NerveColumns
public import WeakUnits.FixedNatural

@[expose] public section

/-! # Recognition of strict Θ nerves

The recursive presentation uses category objects with a constant object
set. Their arrow objects are themselves nerves one dimension lower.
Multiplication and the identity section commute with all the inner
operators. The comparison is an isomorphism on the entire site.
-/
namespace WeakUnits.Theta
open Site Interval Strings
variable {n : Nat} {K L : SetPre (theta n)}

/-- A recursive strict category presenting K. In dimension zero a
presheaf on the point is a set. At the next step we exhibit a category
in presheaves with discrete object set and identify its arrow nerve. -/
inductive PresentationByCategory : ∀ {n}, SetPre (theta n) → Type 1
  | zero (K : SetPre (theta 0)) : PresentationByCategory K
  | succ {n : Nat} {K : SetPre (theta (n+1))} (A : Enriched (theta n))
      (iso : SetIso K A.nerve) (inner : PresentationByCategory A.hom) :
      PresentationByCategory K

namespace PresentationByCategory

noncomputable def recognize : ∀ {n} (K : SetPre (theta n)), StrictSegal (Support.thetaSystem n) K →
    PresentationByCategory K
  | 0, K, _ => .zero K
  | n+1, K, h =>
    let k : StrictSegal (Support.wreathSystem (Support.thetaSystem n)) K := h
    let s := spine k
    let c := (Collapse.thetaClosed n).connected
    .succ (category s c) (iso s c) (recognize (homs K) (hom_strict (theta_constant n) k))

theorem strict (p : PresentationByCategory K) : StrictSegal (Support.thetaSystem n) K := by
  induction p with
  | zero K =>
    intro x
    have e : (Support.thetaSystem 0).core x = full _ :=
      Part.ext fun _ => iff_of_true trivial trivial
    rw [e]
    exact UniqueOn.refl _ _
  | @succ n K A e _ ih =>
    exact fun x => (nerve_strict A (theta_constant n) ih x).transfer e.symm

theorem characterization : StrictSegal (Support.thetaSystem n) K ↔
    Nonempty (PresentationByCategory K) :=
  ⟨fun h => ⟨recognize K h⟩,fun ⟨p⟩ => p.strict⟩

end PresentationByCategory

variable {N : SetPre (theta n)} {T : Pre (theta (n+1))}

noncomputable def assignedCategory (a : Transform N.const (T.pull (Reduction.top n).i))
    (B : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    PresentationByCategory (assigned a).pi :=
  .recognize _ (assigned_boundary a B.strict f k).strict

theorem fixedBoundaryCategory {B : SetPre (theta 3)} {X : Pre (theta 4)}
    (b : PresentationByCategory B) (a : Transform B.const (X.pull (Reduction.top 3).i))
    (f : SegalFibrant (Support.thetaSystem 4) X) (k : (topRim 3).ZeroFibres X) :
    ∃ D : SetPre (theta 4), Nonempty (PresentationByCategory D) ∧
      ∃ (j : SetIso B (D.pull (Reduction.top 3).i)) (q : Transform (assigned a) D.const)
        (_ : Transform (assigned a) X),
        (∀ x, Pasting.TrivialFibration (q.val x)) ∧
        ∀ p : TopPair B,
          ∃ v : ((topRim 3).fibre X (TopPair.labelled p a)).components → TopPair.Cells D j p,
            Function.Injective v ∧ ∀ t, ∃ c, v c = t := by
  obtain ⟨D,j,q,t,h,u,w⟩ := four_cells a b.strict f k
  exact ⟨D,⟨.recognize D h⟩,j,q,t,u,w⟩

end WeakUnits.Theta
