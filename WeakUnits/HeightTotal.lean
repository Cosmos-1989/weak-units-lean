module
public import WeakUnits.IsomorphicSubdomains

@[expose] public section

/-! # The action on full labels of a composite change of site -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Site.PathRestriction
variable {C D E : Cat} {V : Pre C} {T : Pre D} {R : Pre E}
    {X : SetPre C} {Y : SetPre D} {Z : SetPre E}
    {A B : Part X}

namespace Domains
variable (I : Domains X V Y T)

theorem at_eq {a : Part Y} (d : I.part A = a) {k : Nat}
    (p : (space A V).obj k) {x} (t : Y.obj x) (u : a.has t) (v : (I.part A).has t) :
    Label.val ((I.atPart A d).to.app p) t u = Label.val ((I.compare A).to.app p) t v := by
  subst a
  rfl

theorem total_value {k : Nat} (p : (space (Site.full X) V).obj k) {x} (t : Y.obj x)
    (u : (I.part (Site.full X)).has t) :
    Label.val (I.total.to.app p) t trivial =
      Label.val ((I.compare (Site.full X)).to.app p) t u :=
  I.at_eq I.full p t _ u

theorem total_seq (J : Domains Y T Z R) :
    (I.seq J).total.to = I.total.to.thenMap J.total.to := by
  have h (a : Part X) (b : Part Y) (c : Part Z)
      (u : I.part a = b) (v : J.part b = c) (w : (I.seq J).part a = c) :
      ((I.seq J).atPart a w).to =
        (I.atPart a u).to.thenMap (J.atPart b v).to := by
    subst b
    subst c
    rfl
  exact h _ _ _ I.full J.full (I.seq J).full

end Domains

end
end WeakUnits.Theta.Positive.PureSite.Extension
