module
public import WeakUnits.FactorOverlap
public import WeakUnits.FactorFiltration

@[expose] public section

/-! # The proper-factor filtration between two families of pure terms -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

structure Range (P : SetPre (siteCat n)) where
  start : Cell P → Prop
  stop : Cell P → Prop
  left : Closed start
  right : Closed stop
  le : ∀ ⦃p⦄, start p → stop p
  wf : WellFounded (InvImage (Factor P)
    (fun w : {p : Cell P // stop p ∧ ¬ start p} => w.val))

namespace Range
variable (R : Range P)

abbrev New := {p : Cell P // R.stop p ∧ ¬ R.start p}

def order : Relative.Order R.New where
  factor v w := Factor P v.val w.val
  trans := Relation.TransGen.trans
  earlier v w := Factor P v.val w.val
  wf := R.wf
  smaller e := e

theorem irrefl (w : R.New) : ¬ Factor P w.val w.val := by
  induction w using R.wf.induction with
  | h v ih => exact fun e => ih v e e

abbrev stage (w : R.New) := canonical w.val (R.irrefl w)

theorem initial : Below (sections R.left) (sections R.right) :=
  fun _ h => ⟨h.1,fun t => R.le (h.2 t)⟩

def filtration : Filtration (sections R.left) (sections R.right) R.order where
  initial := R.initial
  boundary w := sections (R.stage w).closed
  piece w := sections (R.stage w).extended
  attach _ _ _ h := ⟨h.1,fun t => .inl (h.2 t)⟩
  inside w _ _ h := ⟨h.1,fun t =>
    (h.2 t).elim (fun k => R.right.down k w.property.1) (fun k => k.symm ▸ w.property.1)⟩
  nested e _ _ h := ⟨h.1,fun t =>
    (h.2 t).elim (fun k => Relation.TransGen.trans k e) (fun k => k.symm ▸ e)⟩
  meet w _ s hs h := ⟨hs.1,fun t => (h.2 t).resolve_right
    (fun e => w.property.2 ((congrArg R.start e).mp (hs.2 t)))⟩
  covers := by
    intro a s h k
    have t : ¬ low n a := fun e => k ⟨h.1,fun l => (l e).elim⟩
    let w : R.New := ⟨total t s,h.2 t,fun e => k ⟨h.1,fun _ => e⟩⟩
    exact ⟨w,⟨h.1,fun _ => .inr rfl⟩,fun g => R.irrefl w (g.2 t)⟩
  first := by
    intro v w a s h k j
    have t : ¬ low n a := fun e => k ⟨h.1,fun l => (l e).elim⟩
    have e : total t s = v.val := (h.2 t).resolve_left (fun l => k ⟨h.1,fun _ => l⟩)
    rcases j.2 t with u | u
    · exact .inr ((congrArg (fun d => Factor P d w.val) e).mp u)
    exact .inl (Subtype.ext (e.symm.trans u))

/-- A ranking need only decrease at direct proper subpastings. -/
def ofRank {D E : Cell P → Prop} (d : Closed D) (e : Closed E) (i : ∀ ⦃p⦄, D p → E p)
    {m : Cell P → Nat} (k : Ranked m) : Range P where
  start := D
  stop := E
  left := d
  right := e
  le := i
  wf := InvImage.wf _ (WellFounded.transGen (Subrelation.wf
    (r := (measure m).rel) (fun h => k h) (measure m).wf))

end Range


end Term

end
end WeakUnits.Theta.Positive.PureSite
