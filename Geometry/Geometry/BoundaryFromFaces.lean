module
public import Geometry.FreeAttachingMaps

@[expose] public section

/-! # Both faces determine the map on every proper shape -/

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

variable {d : GlobeFaces (Support.thetaSystem n) y z} {a : I → Bool → A.obj y}

def face (d : GlobeFaces (Support.thetaSystem n) y z) (i : I) (e : Bool) :
    (walls I z).obj y :=
  ⟨i,d.face e,((Support.thetaSystem n).proper_iff _).mpr (d.misses e)⟩

def HasFaces (d : GlobeFaces (Support.thetaSystem n) y z) (a : I → Bool → A.obj y)
    (u : NatMap (walls I z) A) := ∀ i e, u.app (face d i e) = a i e

theorem face_ext (d : GlobeFaces (Support.thetaSystem n) y z)
    {u v : NatMap (walls I z) A}
    (k : ∀ (i : I) e, u.app (face d i e) = v.app (face d i e)) : u = v := by
  apply NatMap.ext
  rintro x ⟨i,f,r⟩
  obtain ⟨e,g,b⟩ := d.cover f (((Support.thetaSystem n).proper_iff f).mp r)
  have p : (⟨i,f,r⟩ : (walls I z).obj x) = (walls I z).res g (face d i e) :=
    congrArg (Sigma.mk i) (Subtype.ext b.symm)
  rw [p,u.natural,v.natural,k]

include h in
theorem unique_faces (k : GlobularTest.Free d l t a) :
    ∃! u, HasFaces d a u := by
  have b : HasFaces d a (wall h) := fun i e => side h k i e (((Support.thetaSystem n).proper_iff _).mpr (d.misses e))
  exact ⟨wall h,b,fun u m => face_ext d fun i e => (m i e).trans (b i e).symm⟩

theorem independent {B' : SetPre (theta n)} {l' : NatMap A B'} {t' : I → B'.obj z}
    (h' : GlobularTest.Pastes (Support.thetaSystem n) z l' t')
    (k : GlobularTest.Free d l t a) (k' : GlobularTest.Free d l' t' a) :
    wall h = wall h' :=
  face_ext d fun i e => (side h k i e (((Support.thetaSystem n).proper_iff _).mpr (d.misses e))).trans (side h' k' i e (((Support.thetaSystem n).proper_iff _).mpr (d.misses e))).symm

end FreeAttachment
end
end WeakUnits.Geometry.Sites
