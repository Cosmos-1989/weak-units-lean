module
public import Geometry.HornBaseChange
public import Geometry.FibrantPullback

@[expose] public section

/-! # Right properness for simplicial sets with arbitrary base and total space -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForKanRightProper : ModelCategory SSet.{0} := model
variable {A B E D X Y : SSet.{0}} {i : A ⟶ B} {p : E ⟶ B}
  {f : D ⟶ A} {g : D ⟶ E} (w : IsPullback f g i p)

include w in
theorem right_proper (a : WeakEquivalence i) (k : Fibration p) : WeakEquivalence g := by
  let d := MorphismProperty.factorizationData (HomotopicalAlgebra.cofibrations SSet.{0})
    (trivialFibrations SSet.{0}) i
  obtain ⟨hp,wp⟩ := (mem_trivialFibrations_iff _).mp d.hp
  have wi : WeakEquivalence d.i := weakEquivalence_of_postcomp_of_fac d.fac
  have t := (acyclic d.i).mpr ⟨(cofibration d.i).mp ((cofibration_iff _).mpr d.hi),wi⟩
  let r := pullback.fst p d.p
  let s := pullback.snd p d.p
  have z : IsPullback r s p d.p := IsPullback.of_hasPullback _ _
  have v : g ≫ p = (f ≫ d.i) ≫ d.p := by rw [Category.assoc,d.fac,w.w]
  let m := z.lift _ _ v
  have e : m ≫ r = g := z.lift_fst _ _ _
  have l : IsPullback m f s d.i := by
    apply IsPullback.of_right _ (z.lift_snd _ _ v) z
    rw [e,d.fac]
    exact w.flip
  have h := pullback_anodyne l.flip t (FibrantBaseChange.along r z k)
  have am : WeakEquivalence m := ((acyclic m).mp h).2
  have ar := FibrantBaseChange.trivial r z hp wp
  rw [← e]
  infer_instance

theorem pullback_weak (a : Small.weak i) (k : SingleSite.HornFibration p) :
    ∀ {T : SSet.{0}} {u : T ⟶ A} {v : T ⟶ E}, IsPullback u v i p → Small.weak v :=
  fun s => (weak _).mp (right_proper s ((weak _).mpr a) k)

end
end WeakUnits.Geometry.KanQuillen
