module
public import WeakUnits.PureFactors

@[expose] public section

/-! # The intersection with a new labelled shape is its proper part -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

namespace Step
variable (A : Step p)

theorem extended : Closed (fun q => A.old q ∨ q = p) := by
  intro q r e h
  cases h with
  | inl v => exact .inl (A.closed e v)
  | inr v => subst r; exact .inl (A.ready e)

abbrev larger := (sections A.extended).asPre

def smaller : Part A.larger where
  has s := (sections A.closed).has s.val
  stable f _ k := (sections A.closed).stable f k

def topCell : A.larger.obj (peak n) :=
  ⟨p,peak_real _,fun _ => .inr (total_peak p)⟩

theorem new_top : ¬ A.smaller.has A.topCell :=
  fun h => A.fresh ((congrArg A.old (total_peak p)).mp (h.2 (peak_high n)))

variable {A} {s : A.larger.obj b}

theorem high (u : ¬ A.smaller.has s) : ¬ low n b :=
  fun h => u ⟨s.property.1,fun t => (t h).elim⟩

theorem new_total (u : ¬ A.smaller.has s) (v : ¬ low n b) : total v s.val = p :=
  (s.property.2 v).resolve_left fun h => u ⟨s.property.1,fun _ => h⟩

theorem old_iff (u : ¬ A.smaller.has s) (f : (siteCat n).hom a b) :
    A.smaller.has (A.larger.res f s) ↔ ¬ (system n).active f := by
  constructor
  · intro r e
    have h : ¬ low n a := fun k => high u ((bound n).active e k)
    have g : A.old (total h (P.res f s.val)) := r.2 h
    rw [total_res f e h (high u),new_total u] at g
    exact A.fresh g
  intro e
  refine ⟨source_real f s.property.1,fun h => ?_⟩
  have d := Direct.part h (high u) s.val f e
  rw [new_total u] at d
  exact A.ready d

theorem overlap (u : ¬ A.smaller.has s) : Attachment.cut A.smaller s = (system n).proper b :=
  Part.ext fun f => (old_iff u f).trans ((system n).proper_iff _).symm

theorem atomic (A : Step p) : Atomic A.smaller A.topCell := by
  intro a f h
  obtain ⟨rfl,r⟩ := only_top f (high h)
  exact ⟨rfl,r⟩

theorem boundary (A : Step p) : Attachment.cut A.smaller A.topCell = (bound n).sk (peak n) :=
  (overlap A.new_top).trans (top_boundary n).symm

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
