module
public import WeakUnits.RelabelPresentations

@[expose] public section

/-! # Strict inverses for relabelling any category of punctured presentations -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Ordinary Bar
noncomputable section
variable {n : Nat} {P Q : SetPre (siteCat n)} {p : Cell P}

theorem same_label {i j : Presentation p} (a : i.src = j.src) (b : HEq i.label j.label) :
    i = j := by
  cases i; cases j
  cases a; cases b
  rfl

theorem same_active {a b c d : Presentation p} (i : a = c) (j : b = d)
    {f : (presentations p).Hom a b} {g : (presentations p).Hom c d}
    (e : HEq f.val g.val) : HEq f g := by
  cases i; cases j
  exact heq_of_eq (Subtype.ext (eq_of_heq e))

variable (u : SetIso P Q) (x : Cell P)

theorem strict_unchange :
    seq (change u.to x) (inverseChange u x) = Bar.ident (presentations x) := by
  have e (a : Presentation x) : (inverseChange u x).obj ((change u.to x).obj a) = a :=
    same_label rfl (heq_of_eq (u.left a.label))
  apply Bar.fun_ext e
  intro a b f
  exact same_active (e a) (e b) HEq.rfl

theorem strict_rechange :
    seq (inverseChange u x) (change u.to x) = Bar.ident (presentations (u.to.app x)) := by
  have e (a : Presentation (u.to.app x)) : (change u.to x).obj ((inverseChange u x).obj a) = a :=
    same_label rfl (heq_of_eq (u.right a.label))
  apply Bar.fun_ext e
  intro a b f
  exact same_active (e a) (e b) HEq.rfl

end
end WeakUnits.Theta.Positive.PureSite.Term
