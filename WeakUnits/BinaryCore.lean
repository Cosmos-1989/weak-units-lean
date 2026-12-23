module
public import WeakUnits.BinarySupport

@[expose] public section

/-! # Core and lower skeleton of a binary shape on the pure site -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

namespace Binary

abbrev pos (i : Fin n) : (siteCat n).Obj := some ⟨shape n i,isPure n i⟩

theorem real (i : Fin n) : pos i ≠ (siteCat n).pt := fun h => nomatch h

theorem proper (i : Fin n) : (system n).proper (pos i) = union (pos i) := by
  apply Part.ext
  intro a f
  refine ((system n).proper_iff f).trans (Iff.trans ?_ (membership f (real i)).symm)
  cases a with
  | none => cases f
  | some a =>
    have g : ((system n).core (pos i)).has f ↔
        (Support.thetaSystem n).globe ((Support.thetaSystem n).image f.val) := by
      exact iff_of_eq (congrArg (system n).globe
        (Augmented.image (closed n) (x := a) (y := ⟨_,isPure n i⟩) f.val f.property))
    rw [g]
    change ¬ (Support.thetaSystem n).active f.val ↔ _ ∨ (height n).low a.val
    let S := Support.thetaSystem n
    obtain ⟨p,q,w⟩ := S.spec f.val
    constructor
    · intro h
      apply Classical.or_iff_not_imp_left.mpr
      intro v
      apply Classical.byContradiction
      intro l
      have e := (tall_iff n _).mpr l
      have c := (tall n _).mpr ((Rect.dimensions n (S.principal f.val) (support n f.val f.property)
        p n).mp ((tall n _).mp e))
      have d := covers n i (S.embed f.val) (pure_support n f.val f.property a.property) c q v
      exact h ((congrArg S.active w).mp (S.active_mul p d))
    rintro (k|k) h
    · exact not_globe n i ((congrArg S.globe (S.self_image f.val h)).mp k)
    exact (tall_iff n _).mp (isTall n i) ((height n).active h k)

/-- Lemma 12.2, with arbitrary ambient dimension and arbitrary vertical
parameters. The restriction has lifts against all simplicial boundaries. -/
theorem core_extension (i : Fin n) {Y : Pre (siteCat n)} (h : SegalFibrant (system n) Y) :
    TrivialFibration (restrictMap Y (top (union (pos i)))) :=
  enlarged h _

theorem four (i : Fin 4) {Y : Pre (siteCat 4)} (h : SegalFibrant (system 4) Y) :
    TrivialFibration (restrictMap Y (top ((system 4).proper (pos i)))) := by
  rw [proper]
  exact core_extension i h

end Binary
end
end WeakUnits.Theta.Positive.PureSite
