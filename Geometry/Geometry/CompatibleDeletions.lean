module
public import Geometry.StrictMulticoequalizer
public import WeakUnits.DeletionDiamond
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

@[expose] public section

/-! # Simultaneous descent across two distinct elementary collapses -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Dimension Theta.Dimension.Quotients
namespace CollapseQuotient
variable {C : Theta.Cat} {n : ℕ} {x y z : (theta n).Obj}
variable {t g w : (theta n).Obj}
    {p : (theta n).hom x y} {q : (theta n).hom x z}
    {r : (theta n).hom y t} {s : (theta n).hom z t}
    {i : (theta n).hom g x} {j : (theta n).hom w x}

structure Square (p : (theta n).hom x y) (q : (theta n).hom x z)
    (r : (theta n).hom y t) (s : (theta n).hom z t) : Prop where
  first : Split p
  second : Split q
  residual : Split r
  commutes : (theta n).mul p r = (theta n).mul q s
  descend : ∀ (F : SetPre (theta n)), StrictSegal (Support.thetaSystem n) F →
    ∀ (a : F.obj y) (b : F.obj z), F.res p a = F.res q b →
      ∃ c, F.res r c = a ∧ F.res s c = b

theorem square (u : Removes i p) (v : Removes j q)
    (hw : (Support.thetaSystem n).globe w) (hj : (Support.thetaSystem n).inert j)
    (a : Removes ((theta n).mul j p) r)
    (e : (theta n).mul p r = (theta n).mul q s) : Square p q r s := by
  refine ⟨u.split,v.split,a.split,e,?_⟩
  intro F k l m b
  have h : Respects (yo t) F ((theta n).mul p r) (F.res p l) := by
    intro h f hh hf d
    rcases (two_losses u a hw hj (is_terminal_generator v hw hj) f hh hf).mp d with
      ⟨rfl,w⟩|⟨rfl,w⟩
    · cases eq_of_heq w
      exact imposed p l f hh hf u.lost
    cases eq_of_heq w
    rw [b]
    exact imposed q m f hh hf v.lost
  obtain ⟨c,d,_⟩ := (strict_quotient (Collapse.compose u.split a.split) k).mp h
  refine ⟨c,injective u.split F ((F.comp _ _ _).trans d),injective v.split F ?_⟩
  rw [F.comp,← e,d,b]

theorem shapes (d : Square p q r s) :
    IsPushout (C := Shape (theta n)) (Z := x) (X := y) (Y := z) (P := t) p q r s := by
  apply IsPushout.mk' d.commutes
  · intro T f g e _
    exact injective d.residual (yo T) e
  intro T f g e
  exact d.descend (yo T) (Strings.Representable.strict_yo T) f g e

end CollapseQuotient
end
end WeakUnits.Geometry.Sites
