module
public import WeakUnits.LocalEquivalences

@[expose] public section

/-! # The small-diagram criterion for classifying diagrams and their reflections -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n : Nat}
variable {X Y P Q Z : Space.{1} n} {f : Hom X Y} {g : Hom Y X}
    (l : Local (Hom.id X) (f.comp g)) (r : Homotopic (g.comp f) (Hom.id Y))
include l r

theorem local_square :
    ∃ (A B : Space.{1} n) (j : Hom X A) (i : Hom Y B) (p : Hom A B),
      Fibrant A ∧ Fibrant B ∧ Anodyne j ∧ Anodyne i ∧ Trivial p ∧ j.comp p = f.comp i :=
  ⟨_,_,enter f,eta Y,compare f,total_fibrant f,isFibrant Y,enter_anodyne f,
    eta_anodyne Y,comparison l r,rfl⟩

theorem local_mapping (d : Fibrant Z) : Invertible (pre f Z) :=
  mapping (comparison l r) d

theorem local_reflection (u : Hom X P) (v : Hom Y Q) (m : Hom P Q)
    (a : Fibrant P) (b : Fibrant Q)
    (up : Invertible (restrict u P)) (uq : Invertible (restrict u Q))
    (vp : Invertible (restrict v P)) (vq : Invertible (restrict v Q))
    (e : Homotopic (u.comp m) (f.comp v)) : Invertible m := by
  have eq {D : Space.{1} n} (h : Fibrant D) (j : Invertible (restrict u D))
      (k : Invertible (restrict v D)) : Invertible (restrict m D) := by
    have t : Invertible (restrict (u.comp m) D) :=
      (k.comp (invertible_restrict (comparison l r) h)).replace (e.symm.before _).zero
    exact j.cancel_right t
  exact detect (eq a up vp) (eq b uq vq)

end
end WeakUnits.Rezk.Kan
