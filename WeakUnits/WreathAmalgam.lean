module
public import WeakUnits.PureBinaryPorts
public import WeakUnits.WreathIntervals

@[expose] public section

/-! # Pushouts in a wreath product with control of positive arrows -/

namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath Rect
open Pasting (Arrow)
noncomputable section

namespace Joining
variable {C : Cat} {W : Wide C} {o x y z : C.Obj}
    {l r : C.hom o x} {p q : C.hom x y} {X Y : Shape C}

/-- The pushout in the whole category, with a criterion for the
mediating map to belong to a fixed wide subcategory. -/
structure Amalgam (W : Wide C) (l r : C.hom o x) (p q : C.hom x y) : Prop where
  comm : C.mul l p = C.mul r q
  glued : ∀ {z} (f g : C.hom x z), C.mul l f = C.mul r g →
    ∃ h : C.hom y z, C.mul p h = f ∧ C.mul q h = g ∧ (W.has f → W.has g → W.has h)
  ext : ∀ {z} (a b : C.hom y z), C.mul p a = C.mul p b → C.mul q a = C.mul q b → a = b

theorem read_up (a : C.hom x y) (f : Hom (susp y) Y)
    (i : Fin 1) (j : Fin Y.len) (h : Cross f.outer i j) :
    (mul (up a) f).inner i j h = C.mul a (f.inner i j h) :=
  component (up a) f i i j (self i) h h

theorem match_up {f g : Hom (susp x) Y} (e : mul (up l) f = mul (up r) g)
    (i : Fin 1) (j : Fin Y.len) (u : Cross f.outer i j) (v : Cross g.outer i j) :
    C.mul l (f.inner i j u) = C.mul r (g.inner i j v) :=
  (read_up l f i j u).symm.trans ((Support.Wreath.inner_eq e _ _ u v).trans (read_up r g i j v))

theorem susp_ext (a : Amalgam W l r p q) (f g : Hom (susp y) Y)
    (s : mul (up p) f = mul (up p) g) (t : mul (up q) f = mul (up q) g) : f = g := by
  have e := congrArg Hom.outer s
  refine Hom.ext e ?_
  intro i j u v
  exact a.ext _ _ (match_up s i j u v) (match_up t i j u v)

end Joining
end
end WeakUnits.Theta.Positive
