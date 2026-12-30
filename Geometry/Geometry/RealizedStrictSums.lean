module
public import Geometry.PartitionRealization
public import Geometry.GeometricPasting
public import WeakUnits.CanonicalSumEquivalence

@[expose] public section

/-! # Topological disjoint unions under recursive realization, with the canonical inclusions -/
namespace WeakUnits.Geometry.Disjoint
open CategoryTheory Limits
open Cells.Native
open Cells.Native.Union.Real
open Theta Theta.Site Theta.Positive
noncomputable section
variable {I : Type} {n : ℕ} (F : I → Globular.Model n) (t : (theta n).Obj)
abbrev atShape (i : I) := (part F i).obj t
abbrev embed (i : I) := (Assembly.includeSum (part F) i).val t

theorem section_partition : Pasting.Partition.Disjoint (E := atShape F t) (K := (target F).obj t)
    (embed F t) := by
  constructor
  · intro m b y
    exact ⟨y.1,y.2,rfl⟩
  · intro m i j x y e
    exact congrArg (fun z : Σ _ : Unit, ((target F).obj t).obj m => z.2.1) e
  · intro i m x y e
    exact eq_of_heq (Sigma.mk.inj e).2

abbrev familySpace := Σ i, space (atShape F t i)
abbrev sumSpace := space (((union F).real PUnit.unit).obj t)

def sumEquivalence : ContinuousMap.HomotopyEquiv (familySpace F t) (sumSpace F t) :=
  (homeomorphism (section_partition F t)).toHomotopyEquiv.trans
    (of_hequiv (pointwise F t)).choose

theorem restriction (i : I) (x : space (atShape F t i)) :
    (sumEquivalence F t).toFun ⟨i,x⟩ =
      realize (((inc F i).send).val t) x := by
  change (of_hequiv (pointwise F t)).choose.toFun
    (homeomorphism (section_partition F t) ⟨i,x⟩) = _
  rw [(of_hequiv (pointwise F t)).choose_spec, homeomorphism_apply]
  change (realize (embed F t i) ≫ realize ((comparison F).val t)) x = _
  unfold realize
  rw [← Functor.map_comp]
  rfl

end
end WeakUnits.Geometry.Disjoint
