module
public import WeakUnits.AntichainNerve

@[expose] public section

/-! # The universal extension on the two kinds of generators -/

namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary Incidence Cube Axis Construction

variable {P : Rules} {Z : Three P} (C : Computad Z)
noncomputable section

/-- For a fixed map out of the one-skeleton, prescribe values on old letters
and three-generators independently. Compatibility is checked on the two
faces of each generator. The target can change all objects and paths. -/
theorem free_letters {M : SetPre (theta 4)} (h : StrictSegal (Support.thetaSystem 4) M)
    (p : NatMap C.one M) (old : P.Box → M.obj disk₂) (new : Z.shape.Box → M.obj disk₂)
    (g : ∀ i e, M.res (faces₂.face e) (old i) =
      p.app (x := disk₁) (C.barPlane.box_end (.inr i) e))
    (k : ∀ i e, M.res (faces₂.face e) (new i) =
      p.app (x := disk₁) (C.barPlane.box_end (.inl i) e)) :
    ∃ q : NatMap C.barPlane.two M, C.barPlane.second.inc.seq q = p ∧
      (∀ i, q.app (x := disk₂) (C.barPlane.letter₂ (.inr i)) = old i) ∧
      (∀ i, q.app (x := disk₂) (C.barPlane.letter₂ (.inl i)) = new i) ∧
      ∀ r : NatMap C.barPlane.two M, C.barPlane.second.inc.seq r = p →
        (∀ i, r.app (x := disk₂) (C.barPlane.letter₂ (.inr i)) = old i) →
        (∀ i, r.app (x := disk₂) (C.barPlane.letter₂ (.inl i)) = new i) → r = q := by
  let b : Z.enlarged.Box → M.obj disk₂ := Sum.elim new old
  have j (i : Z.enlarged.Box) (e) : M.res (faces₂.face e) (b i) =
      p.app (x := disk₁) (C.barPlane.box_end i e) := by
    cases i with
    | inl u => exact k u e
    | inr u => exact g u e
  obtain ⟨q,t,m,n⟩ := C.barPlane.free_second.universal h p b j
  refine ⟨q,t,fun i => ?_,fun i => ?_,?_⟩
  · rw [← C.barPlane.box_generator]
    exact m (.inr i)
  · rw [← C.barPlane.box_generator]
    exact m (.inl i)
  intro r u l w
  apply n r u
  intro i
  rw [C.barPlane.box_generator]
  cases i with
  | inl i => exact w i
  | inr i => exact l i

end
end WeakUnits.Rewriting.Computad
