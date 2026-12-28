module
public import Geometry.LocalizedBoundaryTest
public import Geometry.FullSubcomplex
public import WeakUnits.CoveredSubspaces

@[expose] public section

/-! # Full simplicial subcomplexes determined by unions of components -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open Tamsamani (atVertex)
open Select (Test)
namespace Selected
variable {X Y : Tamsamani.Space.{1} 0}
    (P : Test X) (Q : Test Y)

def sub : (Large.nerve X).Subcomplex where
  obj _ := {x | (Select.part P).has (p := ()) x}
  map d _ h := (Select.part P).stable () (Large.delta d.unop) h

theorem full : sub P = Joyal.full (X := Large.nerve X) P.holds := by
  ext j x
  constructor
  · intro h d
    exact (Select.vertex P _).mp ((sub P).map d h)
  intro h
  exact (Select.contains P 0 x).mpr (h (Large.simplex (Tamsamani.Delta.point 0)).op)

theorem kan (h : Fibrant X) : SSet.KanComplex (sub P : SSet) :=
  Large.kan (Closed.fibrant (V := Select.part P) (Select.closed P) h)

variable (f : Tamsamani.Hom X Y) (e : ∀ x, P.holds x ↔ Q.holds (f.app x))

def map (e : ∀ x, P.holds x ↔ Q.holds (f.app x)) : (sub P : SSet) ⟶ (sub Q : SSet) :=
  Large.induced (Select.restrict P Q f e)

theorem commutes : map P Q f e ≫ (sub Q).ι = (sub P).ι ≫ Large.induced f := rfl

theorem detected (d : Invertible f) : SegalFibre.Detected (map P Q f e) :=
  SegalFibre.detect (Select.restrict_equiv P Q f e d)

include e in
theorem preimage : sub P = (sub Q).preimage (Large.induced f) := by
  ext a x
  exact Select.matches_all P Q f e x

open Limits

theorem isPullback :
    IsPullback (sub P).ι (map P Q f e) (Large.induced f) (sub Q).ι := by
  have c := (commutes P Q f e).symm
  have w (s : PullbackCone (Large.induced f) (sub Q).ι) :
      SSet.Subcomplex.range s.fst ≤ sub P := by
    rw [preimage P Q f e]
    rintro a _ ⟨x,rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition a) x
    change (Large.induced f).app a (s.fst.app a x) = (s.snd.app a x).val at h
    change (Large.induced f).app a (s.fst.app a x) ∈ (sub Q).obj a
    rw [h]
    exact (s.snd.app a x).property
  refine ⟨⟨c⟩,⟨PullbackCone.IsLimit.mk c (fun s => SSet.Subcomplex.lift s.fst (w s))
    (fun s => SSet.Subcomplex.lift_ι s.fst (w s)) ?_ ?_⟩⟩
  · intro s
    rw [← cancel_mono (sub Q).ι,Category.assoc,← c,← Category.assoc,
      SSet.Subcomplex.lift_ι,s.condition]
  intro s g h _
  exact (cancel_mono (sub P).ι).mp (h.trans (SSet.Subcomplex.lift_ι _ (w s)).symm)

def raise {S : Tamsamani.Space.{0} 0} (R : Test S) : Test (TupleFrame.enlarge S) where
  holds z := R.holds z.down
  invariant h := R.invariant (congrArg (Tamsamani.pcMap (TupleFrame.leave S) ()) h)

end Selected
end
end WeakUnits.Geometry.Localization
