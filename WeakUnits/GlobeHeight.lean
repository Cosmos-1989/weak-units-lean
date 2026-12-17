module
public import WeakUnits.TopPosition
public import WeakUnits.ThetaHeight

@[expose] public section

/-! # The lower skeleton of the highest globe is its entire boundary -/
namespace WeakUnits.Theta
open Site Collapse

theorem tall_iff (n) (x : (theta n).Obj) : Tall n x ↔ ¬ (height n).low x := by
  induction n with
  | zero => exact iff_of_true trivial id
  | succ n ih =>
    change (∃ i, Tall n (Shape.slot x i)) ↔ ¬ ∀ i, (height n).low (Shape.slot x i)
    simp only [ih]
    exact Classical.not_forall.symm

theorem top_tall (n) : Tall n (topGlobe n).obj := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨(0 : Fin 1),ih⟩

theorem low_or_top (n) (x : (theta n).Obj) (h : (Support.thetaSystem n).globe x) :
    (height n).low x ∨ x = (topGlobe n).obj :=
  Classical.or_iff_not_imp_left.mpr fun k => top_of_tall n x ((tall_iff n x).mpr k) h

theorem low_face {n} {x y} {f : (theta n).hom x y}
    (k : (Support.thetaSystem n).inert f) (h : (Support.thetaSystem n).globe y)
    (l : (Support.thetaSystem n).size x < (Support.thetaSystem n).size y) : (height n).low x := by
  rcases low_or_top n y h with b|rfl
  · exact (height n).inert k b
  rcases low_or_top n x ((Support.thetaSystem n).subglobe k h) with b|rfl
  · exact b
  exact (Nat.lt_irrefl _ l).elim

theorem sk_top (n) :
    (height n).sk (topGlobe n).obj = (Support.thetaSystem n).proper (topGlobe n).obj := by
  let S := Support.thetaSystem n
  apply Part.ext
  intro x f
  constructor
  · intro h
    apply (S.proper_iff f).mpr
    intro a
    exact (tall_iff n _).mp (top_tall n)
      ((S.self_image f a) ▸ (show (height n).low (S.image f) from h))
  intro k
  exact low_face (S.spec f).2.1 (topGlobe n).globe k

end WeakUnits.Theta
