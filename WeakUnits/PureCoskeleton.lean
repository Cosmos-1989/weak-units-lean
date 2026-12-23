module
public import WeakUnits.MatchedPresheaf

@[expose] public section

/-! # Right extension of a strict lower presheaf on pure shapes -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {K : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

theorem source_real (f : (siteCat n).hom b c) (r : c ≠ (siteCat n).pt) :
    b ≠ (siteCat n).pt := by
  rintro rfl
  cases c with
  | none => exact r rfl
  | some => cases f

namespace Restricted
variable (r : c ≠ (siteCat n).pt)
  (s : Label ((system n).core c) ((bound n).cosk K))

def read (f : (siteCat n).hom b c) (g : ((system n).core c).has f)
    (l : ((bound n).sk c).has f) :=
  (s.val f g).val ((siteCat n).unit b)
    ((bound n).source _ ((skeleton f r).mp l))

theorem res (f : (siteCat n).hom b c) (g : ((system n).core c).has f)
    (p : (siteCat n).hom a b) (l : ((bound n).sk b).has p) :
    read r s ((siteCat n).mul p f) (((system n).core c).stable p g)
      ((bound n).target p f l) = (s.val f g).val p l := by
  unfold read
  refine (Label.at_eq (s.natural p f g) _ _).trans ?_
  exact (s.val f g).congr _ l ((siteCat n).left p)

def parts : Label (((system n).core c).inter ((bound n).sk c)) K where
  val f h := read r s f h.1 h.2
  natural := by
    intro a b p f h
    have l := (bound n).source p (low_pre p ((skeleton f r).mp h.2) (source_real f r))
    refine (res r s f h.1 p l).trans ?_
    exact ((s.val f h.1).congr _ _ ((siteCat n).right p).symm).trans
      ((s.val f h.1).natural p ((siteCat n).unit b)
        ((bound n).source _ ((skeleton f r).mp h.2)))

include r in
theorem realize (k : (bound n).StrictBelow K) :
    ∃ t : Label ((bound n).sk c) K, ∀ {b} (f : (siteCat n).hom b c) g,
      (bound n).move f t = s.val f g := by
  obtain ⟨t,e⟩ := ((bound n).sk_strict k c).onto (parts r s)
  refine ⟨t,fun f g => Label.ext fun p l => ?_⟩
  exact (Label.at_eq e _ ⟨((system n).core c).stable p g,(bound n).target p f l⟩).trans
    (res r s f g p l)

include r in
theorem ext (k : (bound n).StrictBelow K) {u v : Label ((bound n).sk c) K}
    (e : ∀ {b} (f : (siteCat n).hom b c), ((system n).core c).has f →
      (bound n).move f u = (bound n).move f v) : u = v := by
  apply ((bound n).sk_strict k c).one
  apply Label.ext
  intro b f h
  have i := (bound n).source ((siteCat n).unit b) ((skeleton f r).mp h.2)
  exact (u.congr h.2 _ ((siteCat n).left f).symm).trans
    ((Label.at_eq (e f h.1) _ i).trans (v.congr _ h.2 ((siteCat n).left f)))

end Restricted

end
end WeakUnits.Theta.Positive.PureSite
