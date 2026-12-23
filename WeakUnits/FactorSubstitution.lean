module
public import WeakUnits.TermPresentations
public import WeakUnits.ProblemChange

@[expose] public section

/-! # Substitution preserves iterated proper factors and acts on presentation categories -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

variable (f : Site.NatMap P Q)

theorem natural_total (h : ¬ low n a) (s : P.obj a) :
    f.app (total h s) = total h (f.app s) := f.natural _ _

theorem direct_image (e : Direct P q p) : Direct Q (f.app q) (f.app p) := by
  cases e with
  | part h k s g w =>
    rw [natural_total,natural_total,f.natural]
    exact .part h k _ g w

theorem factor_image (e : Factor P q p) : Factor Q (f.app q) (f.app p) := by
  induction e with
  | single h => exact .single (direct_image f h)
  | tail _ h ih => exact .tail ih (direct_image f h)

def change (p : Cell P) :
    Ordinary.Fun (Term.presentations p) (Term.presentations (f.app p)) where
  obj i := ⟨_,i.high,i.nonglobe,f.app i.label,
    (natural_total f i.high i.label).symm.trans (congrArg f.app i.value)⟩
  map g := ⟨g.val,g.property.1,(f.natural _ _).symm.trans (congrArg f.app g.property.2)⟩
  one _ := rfl
  mul _ _ := rfl

namespace Step
variable (A : Step p) (H : Step (f.app p))
    (h : ∀ q, A.old q → H.old (f.app q))

def transfer : PairMap A.smaller H.smaller where
  map :=
    { app := fun s => ⟨f.app s.val,s.property.1,fun r => by
        rw [← natural_total]
        exact (s.property.2 r).imp (h _) (congrArg f.app)⟩
      natural := fun g s => Subtype.ext (f.natural g s.val) }
  carry s t := ⟨t.1,fun r => by
    change H.old (total r (f.app s.val))
    rw [← natural_total]
    exact h _ (t.2 r)⟩

def transport : Ordinary.Fun A.stage.punctured H.stage.punctured :=
  Bar.seq (Bar.seq A.decode (change f p)) H.encode

theorem change_nerve :
    Bar.induced (transport f A H) =
      ((Bar.induced A.decode).thenMap (Bar.induced (change f p))).thenMap (Bar.induced H.encode) :=
  rfl

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
