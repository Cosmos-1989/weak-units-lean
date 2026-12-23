module
public import WeakUnits.ExcisionSolutions

@[expose] public section

/-! # Descent from separately named occurrences via a bijection on presentations -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

/-- Only nontrivial presentations of the whole term must lift uniquely. -/
structure Naming (f : Site.NatMap P Q) (p : Cell P) : Prop where
  onto : Function.Surjective (change f p).obj
  one : Function.Injective (change f p).obj

variable (f : Site.NatMap P Q)

namespace Naming
variable {f} {A : Step p} {H : Step (f.app p)}

theorem lift (h : Naming f p) (t : ¬ low n a) (s : Q.obj a)
    (e : total t s = f.app p) : ∃ z : P.obj a, total t z = p ∧ f.app z = s := by
  by_cases g : (system n).globe a
  · obtain rfl := high_globe g t
    exact ⟨p,total_peak _,e.symm.trans (total_peak _)⟩
  obtain ⟨⟨b,u,v,z,r⟩,m⟩ := h.onto ⟨a,t,g,s,e⟩
  change (⟨b,u,v,f.app z,_⟩ : Presentation (f.app p)) = ⟨a,t,g,s,e⟩ at m
  cases m
  exact ⟨_,r,rfl⟩

theorem unique (h : Naming f p) (t : ¬ low n a) (s z : P.obj a)
    (u : total t s = p) (v : total t z = p) (d : f.app s = f.app z) : s = z := by
  by_cases g : (system n).globe a
  · obtain rfl := high_globe g t
    exact (total_peak _).symm.trans (u.trans (v.symm.trans (total_peak _)))
  have m : (change f p).obj ⟨a,t,g,s,u⟩ = (change f p).obj ⟨a,t,g,z,v⟩ := by
    simp only [change,d]
    rfl
  have k : (⟨a,t,g,s,u⟩ : Presentation p) = ⟨a,t,g,z,v⟩ := h.one m
  cases k
  rfl

theorem excision (h : Naming f p) (c : ∀ q, A.old q → H.old (f.app q)) :
    (Step.transfer f A H c).Excision where
  old := by
    intro a s g
    apply Classical.byContradiction
    intro k
    have t := Step.high k
    have e : total t (f.app s.val) = f.app p :=
      (natural_total f t s.val).symm.trans (congrArg f.app (Step.new_total k t))
    exact H.fresh ((congrArg H.old e).mp (g.2 t))
  onto := by
    intro a s g
    have t := Step.high g
    obtain ⟨z,u,v⟩ := h.lift t s.val (Step.new_total g t)
    exact ⟨⟨z,s.property.1,fun _ => .inr u⟩,Subtype.ext v⟩
  one := by
    intro a s z j k e
    exact Subtype.ext (h.unique (Step.high j) _ _ (Step.new_total j _) (Step.new_total k _)
      (congrArg Subtype.val e))

end Naming


end Term

end
end WeakUnits.Theta.Positive.PureSite
