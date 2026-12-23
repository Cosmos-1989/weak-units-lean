module
public import WeakUnits.NativeLayers

@[expose] public section

/-! # Predicates at the last multiplication of a free globular term -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive
namespace Native

/-- The two children are already cells modulo all lower derivations. -/
structure Root (A : Layer S) where
  test : ∀ {i a b c}, S.P i a b c → A.X a → A.X b → Prop
  assoc : ∀ {i a b c d e f} (p : S.P i a b d) (q : S.P i d c f)
      (r : S.P i b c e) (s : S.P i a e f) (x : A.X a) (y : A.X b) (z : A.X c),
    test q (A.op p x y) z ↔ test s x (A.op r y z)
  exchange : ∀ {i j a b c d e f g h k} (_ : i < j)
      (p : S.P j a b e) (q : S.P j c d f) (r : S.P i e f k)
      (s : S.P i a c g) (t : S.P i b d h) (u : S.P j g h k)
      (x : A.X a) (y : A.X b) (z : A.X c) (w : A.X d),
    test r (A.op p x y) (A.op q z w) ↔ test u (A.op s x z) (A.op t y w)

namespace Root

variable {G : B → Type}

variable (R : Root (free S G))

def onTerm {a : B} : Term S G a → Prop
  | .gen _ => False
  | .mul p x y => R.test p (Quotient.mk _ x) (Quotient.mk _ y)

theorem invariant {x y : Term S G a} (h : Eqn x y) :
    R.onTerm x ↔ R.onTerm y := by
  induction h with
  | same => exact Iff.rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih hk => exact ih.trans hk
  | cong p h k _ _ =>
    simp only [onTerm]
    rw [Quotient.sound (s := laws S G _) h, Quotient.sound (s := laws S G _) k]
  | assoc p q r s x y z => exact R.assoc p q r s (Quotient.mk _ x) (Quotient.mk _ y) (Quotient.mk _ z)
  | exchange ij p q r s t u x y z w =>
    exact R.exchange ij p q r s t u (Quotient.mk _ x) (Quotient.mk _ y)
      (Quotient.mk _ z) (Quotient.mk _ w)

def descend (a : B) : (free S G).X a → Prop :=
  Quotient.lift R.onTerm fun _ _ h => propext (R.invariant h)

theorem descend_op (p : S.P i a b c) (x : (free S G).X a) (y : (free S G).X b) :
    R.descend _ ((free S G).op p x y) ↔ R.test p x y :=
  Quotient.inductionOn₂ x y fun _ _ => Iff.rfl

end Root

end Native
end
end WeakUnits.Cells
