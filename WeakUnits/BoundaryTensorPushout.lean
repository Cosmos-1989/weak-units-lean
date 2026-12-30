module
public import WeakUnits.BoundaryTensor

@[expose] public section

/-! # The tensor relative to the boundary is a pushout along a monomorphism -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace BoundaryTensor

theorem boundary_iff (s : Cell B K x n) :
    (∃ z, ((base B K).val x).app (m := n) z = s) ↔ B.has s.label := by
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property
  exact fun h => ⟨⟨_,h⟩,Cell.boundary rfl h⟩

theorem on_open {p q : Cell B K x n} (e : p = q)
    (l : ¬ B.has p.label) (r : ¬ B.has q.label) : p.parameter l = q.parameter r := by
  subst q
  rfl

theorem attachment (B : Part P) (K : Simp) :
    SmallObject.Attachment (B.embed.const.tensor K) (first B.asPre K)
      (variablePart B K) (base B K) where
  comm := Transform.ext fun _ _ v => Cell.boundary rfl v.1.property
  mono := base_mono B K
  cover s := by
    by_cases h : B.has s.label
    · exact Or.inl ((boundary_iff s).mpr h)
    exact Or.inr ⟨(s.label,s.parameter h),Cell.ext rfl fun _ _ => rfl⟩
  boundary p s e := ⟨(⟨p.1,(congrArg B.has (congrArg Cell.label e)).mpr s.property⟩,p.2),rfl⟩
  separate := by
    intro x n p q e k
    have l : ¬ B.has p.1 := fun a => k ((boundary_iff _).mpr a)
    have m : p.1 = q.1 := congrArg Cell.label e
    exact Prod.ext m (on_open e l (show ¬ B.has q.1 from m ▸ l))

theorem pushout (B : Part P) (K : Simp) :
    SmallObject.Pushout (B.embed.const.tensor K) (first B.asPre K)
      (variablePart B K) (base B K) :=
  (attachment B K).pushout

end BoundaryTensor

end WeakUnits.Theta.Attachment
