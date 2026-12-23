module
public import WeakUnits.AugmentedSupport

@[expose] public section

/-! # Least supports on the pure positive site -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {U : Subsite W}

namespace Closed
variable (r : Closed S U)
include r

theorem factor {x z : Place U} (f : Arr U.arrows x z) :
    ∃ (y : Place U) (a : Arr U.arrows x y) (b : Arr U.arrows y z),
      active S U a ∧ inert S U b ∧ mul U.arrows a b = f := by
  cases z with
  | none => exact ⟨none,(),(),trivial,trivial,rfl⟩
  | some z =>
    cases x with
    | none => cases f
    | some x =>
      obtain ⟨p,q,t⟩ := S.spec f.val
      have k := r.embed _ q
      have l := r.image f.val f.property x.property
      have h := r.cancel k (show W.has (C.mul (S.principal f.val) (S.embed f.val))
        from t.symm ▸ (show W.has f.val from f.property))
      exact ⟨some ⟨_,l⟩,⟨_,h⟩,⟨_,k⟩,p,q,Subtype.ext t⟩

theorem lift {x y z t : Place U} {a : Arr U.arrows x y} {b : Arr U.arrows z t}
    (p : active S U a) (q : inert S U b)
    {f : Arr U.arrows x z} {g : Arr U.arrows y t}
    (e : mul U.arrows f b = mul U.arrows a g) :
    ∃ d : Arr U.arrows y z, mul U.arrows a d = f ∧ mul U.arrows d b = g := by
  cases t with
  | none =>
    cases z with
    | none => exact ⟨(),rfl,rfl⟩
    | some => exact False.elim q
  | some t =>
    cases z with
    | none => cases b
    | some z =>
      cases y with
      | none => cases g
      | some y =>
        cases x with
        | none => cases a
        | some x =>
          obtain ⟨d,w,h⟩ := S.lift (a := a.val) (b := b.val) p q
            (f := f.val) (g := g.val) (congrArg Subtype.val e)
          have k : W.has (C.mul d b.val) := h.symm ▸ (show W.has g.val from g.property)
          exact ⟨⟨d,r.cancel b.property k⟩,Subtype.ext w,Subtype.ext h⟩
end Closed

theorem rigid {x y : Place U} {b : Arr U.arrows x y}
    (u : inert S U b) (p : size S U x = size S U y) :
    x = y ∧ HEq b (unit U.arrows x) := by
  cases x <;> cases y
  · exact ⟨rfl,heq_of_eq rfl⟩
  · cases b
  · exact False.elim u
  rename_i x y
  obtain ⟨i,h⟩ := S.rigid (b := b.val) u p
  obtain rfl : x = y := Subtype.ext i
  exact ⟨rfl,heq_of_eq (Subtype.ext (eq_of_heq h))⟩

end Augmented
end
end WeakUnits.Theta.Positive
