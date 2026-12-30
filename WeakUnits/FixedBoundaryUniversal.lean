module
public import WeakUnits.RightKan
public import WeakUnits.FixedNatural

@[expose] public section

/-! # A choice-free universal property for the prescribed lower boundary -/
namespace WeakUnits.Theta
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {X Y Z K : Pre C} {F G : Pre D}
/-- The universal property of the pullback of the two right Kan
extensions over a prescribed labelling of the lower site. -/
structure FixedBy (i : Fun D C) (a : Transform F (X.pull i))
    (p : Transform K X) (q : Transform (K.pull i) F) : Prop where
  square : p.pull i = q.thenMap a
  maps : ∀ {W : Pre C} (u : Transform W X) (v : Transform (W.pull i) F),
    u.pull i = v.thenMap a → ∃ t : Transform W K, t.thenMap p = u ∧
      (t.pull i).thenMap q = v ∧ ∀ l : Transform W K, l.thenMap p = u →
        (l.pull i).thenMap q = v → l = t

namespace Basis
variable (b : Basis d H)

theorem evaluate_unit (u : Transform Z X) :
    b.evaluate (u.thenMap (d.unit X)) = u.pull H.i :=
  Transform.ext fun _ _ _ => X.ident _

theorem evaluate_post (v : Transform Z (d.right Y)) (a : Transform Y X) :
    b.evaluate (v.thenMap (d.map a)) = (b.evaluate v).thenMap (a.pull H.i) := rfl

theorem evaluate_pre (v : Transform Z (d.right Y)) (a : Transform K Z) :
    b.evaluate (a.thenMap v) = (a.pull H.i).thenMap (b.evaluate v) := rfl

theorem evaluate_inj {u v : Transform Z (d.right X)} (h : b.evaluate u = b.evaluate v) :
    u = v :=
  (b.extend_evaluate _).symm.trans ((congrArg b.rightExtend h).trans (b.extend_evaluate _))

theorem universal (a : Transform Y X) :
    FixedBy H.i (a.pull H.i) (d.forget a) (b.evaluate (d.skeleton a)) where
  square := (b.evaluate_unit _).symm.trans
    ((congrArg b.evaluate (d.fixed_square a)).trans (b.evaluate_post _ _))
  maps := by
    intro W u v h
    obtain ⟨s,e,_⟩ := b.rightKan v
    have t : u.thenMap (d.unit X) = s.thenMap (d.map a) := by
      apply b.evaluate_inj
      rw [b.evaluate_unit,b.evaluate_post,e,h]
    obtain ⟨r,l,m,k⟩ := pullback.universal _ _ u s t
    refine ⟨r,l,(congrArg b.evaluate m).trans e,?_⟩
    intro y g f
    exact k y g (b.evaluate_inj (f.trans e.symm))

end Basis

end
end WeakUnits.Theta
