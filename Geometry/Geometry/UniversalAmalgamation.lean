module
public import Geometry.HomotopyAmalgamation

@[expose] public section

/-! # The same boundary pushout presents every free solution on fixed generators -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.Positive

open Theta.NerveStep
namespace FreeAttachment
variable {n : ℕ} {I : Type} {A B : SetPre (theta n)} {z y : (theta n).Obj}
variable {l : NatMap A B} {t : I → B.obj z}
    (h : GlobularTest.Pastes (Support.thetaSystem n) z l t)

open PastingStep (Tested)

structure Conclusion (v : NatMap (walls I z) A) (l : NatMap A B) (t : I → B.obj z) : Prop where
  square : Shapes (boundaries v) (rimsMap I z) (left v) (right v)
  cofibration : CategoryTheory.Mono (rimsMap I z)
  mapping : ∀ T, Fibrant T → FibrantSquare (pre (right v) T) (pre (left v) T)
    (pre (rimsMap I z) T) (pre (boundaries v) T)
  existence : ∃! f : amalgamation v ⟶ simplicial B.const,
    left v ≫ f = old l ∧ right v ≫ f = labels t
  comparison : ∀ f : amalgamation v ⟶ simplicial B.const,
    left v ≫ f = old l → right v ≫ f = labels t →
      Tested f ∧ ∀ i : I, (Sigma.ι (Repeated.summands I (yo z)) i ≫ right v) ≫ f =
        transform (Site.yoneda B (t i)).const
  arbitrary : ∀ {U : Full (theta n)} {i : simplicial A.const ⟶ U} {j : globes I z ⟶ U},
    IsPushout (boundaries v) (rimsMap I z) i j →
      ∀ f : U ⟶ simplicial B.const, i ≫ f = old l → j ≫ f = labels t → Tested f

theorem conclusion : Conclusion (wall h) l t := by
  refine ⟨spaces _,mono I z,homotopy _,⟨paste h,⟨old_part h,new_part h⟩,?_⟩,?_,?_⟩
  · intro f e
    exact (isPushout _).hom_ext (e.1.trans (old_part h).symm) (e.2.trans (new_part h).symm)
  · intro f a b
    have p : f = paste h :=
      (isPushout _).hom_ext (a.trans (old_part h).symm) (b.trans (new_part h).symm)
    subst f
    exact ⟨tested h,on_generator h⟩
  exact fun w _ a b => any_pushout h w a b

variable {d : GlobeFaces (Support.thetaSystem n) y z} {a : I → Bool → A.obj y}

def Universal (d : GlobeFaces (Support.thetaSystem n) y z) (a : I → Bool → A.obj y) :=
  (∃ (B : SetPre (theta n)) (l : NatMap A B) (t : I → B.obj z), GlobularTest.Free d l t a) ∧
  (∃! v, HasFaces d a v) ∧ ∀ v, HasFaces d a v → ∀ {B : SetPre (theta n)}
    (l : NatMap A B) (t : I → B.obj z), GlobularTest.Free d l t a → Conclusion v l t

theorem universal (w : GlobularTest.Attaches d a) : Universal d a := by
  obtain ⟨M,k,p,u⟩ := w.1
  refine ⟨w.1,unique_faces (w.2 k p u) u,?_⟩
  intro v r N m q f
  let h := w.2 m q f
  have e : v = wall h :=
    face_ext d fun i j => (r i j).trans (side h f i j
      (((Support.thetaSystem n).proper_iff _).mpr (d.misses j))).symm
  exact e.symm ▸ conclusion h

end FreeAttachment
end
end WeakUnits.Geometry.Sites
