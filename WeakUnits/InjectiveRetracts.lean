module
public import WeakUnits.MovingRetract

@[expose] public section

/-! # Lifting the retract squares from injective fibrancy -/
namespace WeakUnits.Pasting.PartialMap
variable {Y W : Simp} {B : Sub W} {x y : W.obj n}

theorem val_eq (p : PartialMap B Y) (h : B.has x) (g : B.has y) (e : x = y) :
    p.val x h = p.val y g := by subst x; rfl

end WeakUnits.Pasting.PartialMap

namespace WeakUnits.Theta.Site.Moving
open Pasting
variable {C : Cat} {T : Pre C} {X : SetPre C} {A D : Part X} {Y W : Simp}
    {V : Pasting.Sub Y} {B : Pasting.Sub W} {i : Map Y W} (R : Retract V B i)
    (a : Label A (power T B)) (b : Label D (power T V))
    {h : Below A D} (e : a.post (along T R) = b.restr h)
    {x : C.Obj} {n : Nat}

noncomputable def val (s : D.asPre.obj x) (t : W.obj n) (g : (portion A R s.val).has t) :
    (T.obj x).obj n := by
  classical
  exact if k : A.has s.val then (a.val _ k).val t g.1
    else (b.val _ s.property).val _ (R.land t g.1)

theorem old (s : D.asPre.obj x) (t : W.obj n) (g : B.has t) (k : A.has s.val) :
    val R a b s t ⟨g,.inl k⟩ = (a.val s.val k).val t g := by
  unfold val
  exact dite_eq_left k

include e in
theorem back (s : D.asPre.obj x) (t : W.obj n) (g : B.has t) (k : i.app (R.back.app t) = t) :
    val R a b s t ⟨g,.inr k⟩ = (b.val _ s.property).val _ (R.land t g) := by
  by_cases m : A.has s.val
  · exact (old R a b s t g m).trans
      (((a.val _ m).val_eq _ _ k.symm).trans
        (congrArg (fun r : PartialMap V (T.obj x) => r.val _ (R.land t g)) (Label.at_eq e s.val m)))
  unfold val
  exact dite_eq_right m

theorem fixed {m} (u : Arrow m n) (t : W.obj n) (k : i.app (R.back.app t) = t) :
    i.app (R.back.app (W.act u t)) = W.act u t := by rw [R.back.natural,i.natural,k]

noncomputable def family (e : a.post (along T R) = b.restr h) :
    Variable.Family (start A D R) T where
  atSec s := {
    val := val R a b s
    natural := by
      intro m n u t g
      rcases g with ⟨g,k|k⟩
      · exact (old R a b s _ (B.stable u g) k).trans (((a.val _ k).natural u t g).trans
          (congrArg _ (old R a b s t g k).symm))
      exact (back R a b e s _ (B.stable u g) (fixed R u t k)).trans
        (((b.val _ s.property).val_eq _ _ (R.back.natural u t)).trans
          (((b.val _ s.property).natural u _ (R.land t g)).trans
            (congrArg _ (back R a b e s t g k).symm))) }
  natural := by
    intro x y n f s t g
    let r := D.asPre.res f s
    rcases g with ⟨g,k|k⟩
    · exact (old R a b r t g (A.stable f k)).trans
        ((congrArg (fun p : PartialMap B (T.obj x) => p.val t g) (a.natural f _ k)).trans
          (congrArg _ (old R a b s t g k).symm))
    exact (back R a b e r t g k).trans
      ((congrArg (fun p : PartialMap V (T.obj x) => p.val _ (R.land t g))
        (b.natural f _ s.property)).trans (congrArg _ (back R a b e s t g k).symm))

theorem of_injective (fib : InjectiveFibrant T) : LiftsRetracts T := by
  intro Y W V B i R X A D h a b e
  obtain ⟨d,k⟩ := Variable.lift (incl A D R)
    (fun s => (slide A D R s).anodyne) fib (family R a b e)
  let l : Label D (power T B) :=
    ⟨fun s g => d.atSec ⟨s,g⟩,fun f s g => PartialMap.ext fun t u => d.natural f ⟨s,g⟩ t u⟩
  refine ⟨l,Label.ext ?_,Label.ext ?_⟩
  · intro x s u
    apply PartialMap.ext
    intro n t g
    exact (k ⟨s,h s u⟩ t ⟨g,.inl u⟩ g).trans (old R a b _ t g u)
  intro x s u
  apply PartialMap.ext
  intro n y g
  have t := R.into y g
  have q := congrArg i.app (R.ret y)
  exact (k ⟨s,u⟩ _ ⟨t,.inr q⟩ t).trans
    ((back R a b e ⟨s,u⟩ _ t q).trans ((b.val s u).val_eq _ _ (R.ret y)))

end WeakUnits.Theta.Site.Moving
