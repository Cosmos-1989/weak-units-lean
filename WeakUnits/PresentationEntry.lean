module
public import WeakUnits.ResolvedFillers

@[expose] public section

/-! # Evaluating the relative replacement on the first object of a string -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Entry

def display (p : Bar.String (index D) n) : Entry D p.first.src n :=
  ⟨p.first.label,fun _ => (presentations D p.first.label).lift p ⟨_,P.ident _⟩⟩

theorem first_display (p : Bar.String (index D) n) (h) :
    ((display p).trace h).first.2.val = C.unit p.first.src :=
  congrArg Subtype.val ((presentations D p.first.label).first p ⟨_,P.ident _⟩)

theorem front_display (p : Bar.String (index D) n) (u : Arrow m n) (h) :
    ((change u (display p)).trace h).first.2.val = (p.front u).val := by
  exact C.left (p.front u).val

theorem display_change (p : Bar.String (index D) n) (u : Arrow m n) :
    change u (display p) = pull (p.front u).val (display (p.res u)) := by
  refine ext (p.front u).property.symm (fun _ _ => rfl) ?_
  intro h k
  apply heq_of_eq
  refine (front_display p u h).trans ?_
  exact (C.right _).symm.trans
    (congrArg (C.mul (p.front u).val) (first_display _ (old_before _ k)).symm)

theorem recover_display (s : Entry D x n) (h : ¬ D.has s.label) :
    pull (s.trace h).first.2.val
      (display ((s.trace h).post (presentations D s.label).forget)) = s := by
  refine ext (s.trace h).first.2.property (fun _ _ => rfl) ?_
  intro l k
  apply heq_of_eq
  exact (congrArg (C.mul (s.trace h).first.2.val)
    (first_display _ (old_before _ l))).trans (C.right _)

end Entry
end WeakUnits.Theta.Attachment
