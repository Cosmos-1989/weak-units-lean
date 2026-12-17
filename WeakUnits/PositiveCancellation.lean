module
public import WeakUnits.PositiveMaps

@[expose] public section

/-! # Left cancellation and heredity for positive maps on all finite theta categories -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

theorem Increasing.cancel_right {f g : Arrow m n} {b : Arrow n k}
    (u : Increasing b) (e : f.comp b = g.comp b) : f = g :=
  Arrow.ext fun i h => u.mono (hi := f.bound i h) (hj := g.bound i h)
    (congrArg (fun t => Arrow.atV t i h) e)

def Monic (W : Wide C) :=
  ∀ {x y z} {b : C.hom y z}, W.has b → ∀ {a a' : C.hom x y}, C.mul a b = C.mul a' b → a = a'

theorem monic_step {W : Wide C} (H : Monic W) : Monic W.step := by
  intro X Y Z b hb a a' e
  change Hom Y Z at b
  change Hom X Y at a a'
  change mul a b = mul a' b at e
  refine Hom.ext (Increasing.cancel_right hb.1 (congrArg Hom.outer e)) ?_
  intro i j p p'
  obtain ⟨k,q⟩ := Increasing.hits hb.1 j
  apply H (hb.2 _ _ q)
  exact (component a b i j k p q (compose_cross p q)).symm.trans
    ((Support.Wreath.inner_eq e _ _ _ (compose_cross p' q)).trans (component a' b i j k p' q _))

theorem monic (n) : Monic (site n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _; exact Subsingleton.elim (α := Unit) _ _
  | succ n ih => exact monic_step ih

def Hereditary (W : Wide C) :=
  ∀ {x y z} {a : C.hom x y} {b : C.hom y z}, W.has b → W.has (C.mul a b) → W.has a

theorem hereditary_step {W : Wide C} (H : Hereditary W) : Hereditary W.step := by
  intro X Y Z a b u v
  change Hom X Y at a
  change Hom Y Z at b
  refine ⟨Increasing.cancel v.1,?_⟩
  intro i j h
  obtain ⟨k,q⟩ := Increasing.hits u.1 j
  have e := v.2 i k (compose_cross h q)
  erw [component a b i j k h q (compose_cross h q)] at e
  exact H (u.2 _ _ q) e

theorem hereditary (n) : Hereditary (site n) := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih => exact hereditary_step ih

theorem support (n) {x y} (f : (theta n).hom x y) (h : (site n).has f) :
    (site n).has ((Support.thetaSystem n).principal f) := by
  let S := Support.thetaSystem n
  obtain ⟨_,u,v⟩ := S.spec f
  exact hereditary n (inert_mem n _ u) (v.symm ▸ h)

end Positive
end WeakUnits.Theta
