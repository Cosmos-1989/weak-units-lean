module
public import Geometry.GeneratingUnion
public import Geometry.BoundaryFromFaces
public import Geometry.CanonicalSkeleton

@[expose] public section

/-! # Descent for arbitrary free models and arbitrary pushout cocones -/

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

abbrev spanLeft (I : Type) (z : (theta n).Obj) := transform (rims I z).const
abbrev spanRight (v : NatMap (walls I z) A) := transform v.const
abbrev disks (I : Type) (z : (theta n).Obj) := Repeated.obj I (yo z)
abbrev topCells (t : I → B.obj z) := transform (names t).const
abbrev old (l : NatMap A B) := transform l.const

theorem square : Shapes (spanLeft I z) (spanRight (wall h))
    (transform (generators h).const) (transform (base h).const) :=
  shapes (pushout_of_read (attachment h).pushout)

theorem comm : spanLeft I z ≫ topCells t = spanRight (wall h) ≫ old l :=
  read_injective (Transform.ext fun _ _ u => (boundaryValue h u).symm)

variable {U : Full (theta n)} {i : disks I z ⟶ U} {j : simplicial A.const ⟶ U}
open PastingStep

theorem from_square (w : IsPushout (spanLeft I z) (spanRight (wall h)) i j)
    {f : U ⟶ simplicial B.const} (a : i ≫ f = topCells t) (b : j ≫ f = old l) :
    Tested f := by
  have p := read_pushout w
  obtain ⟨q,r,e,g,u,v⟩ := p.identify (attachment h).pushout
  have k : readMap f = q.thenMap (union h).embed.const := by
    apply p.unique
    · exact (congrArg readMap a).trans
        (congrArg (fun s => Transform.thenMap s (union h).embed.const) e.symm)
    exact (congrArg readMap b).trans
      (congrArg (fun s => Transform.thenMap s (union h).embed.const) g.symm)
  have lift (T) (m : SegalFibrant (Support.thetaSystem n) T) :
      Pasting.TrivialFibration ((readMap f).into T) := by
    rw [k]
    exact Pasting.TrivialFibration.seq (lifting h m)
      (SmallObject.Pushout.identify_maps u v T).trivial
  apply PastingStep.tested
  refine ⟨?_,fun T m => ⟨lift T m, Pasting.TrivialFibration.contracts (lift T m)⟩,?_,?_⟩
  · rw [k]
    exact fun x n _ _ h => SmallObject.Pushout.identify_mono u x n (Subtype.ext h)
  · exact (Entire.Segal.detects _ _).mp fun _ m => Pasting.HEquiv.of_trivial (lift _ m)
  exact (Realization.Completion.detects _).mp
    fun _ m => Pasting.HEquiv.of_trivial (lift _ m.fibrant)

theorem desc (w : IsPushout (spanLeft I z) (spanRight (wall h)) i j) :
    Tested (w.desc (topCells t) (old l) (comm h)) :=
  from_square h w (w.inl_desc _ _ _) (w.inr_desc _ _ _)

def comparison :
    pushout (spanLeft I z) (spanRight (wall h)) ⟶ simplicial B.const :=
  pushout.desc (topCells t) (old l) (comm h)

theorem comparison_tested : Tested (comparison h) :=
  from_square h (IsPushout.of_hasPushout _ _) (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

end FreeAttachment
end
end WeakUnits.Geometry.Sites
