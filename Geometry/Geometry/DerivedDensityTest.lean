module
public import Geometry.DiagramKanModel

@[expose] public section

/-! # Testing Mathlib's derived right Kan unit by coherent cones -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
open Pasting (KanObject HEquiv KanTest)
namespace Sites.Right
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W) (F : PositiveDiagram W)

open Ran

theorem density_iff (k : ∀ x, KanObject ((readPositive F).obj x)) :
    Extension.objectwise (derived L F) ↔ (unit L (readPositive F)).Weak := by
  refine ⟨?_,density L F k⟩
  intro h
  rw [formula] at h
  have p (x) : KanObject ((readPositive F).obj (L.obj x)) := k (L.obj x)
  apply (derivedUnit_iff (F := L) (P := readPositive F) p).mp
  intro x
  have t : KanTest (extract ((explicit L F).app (op x))) := by
    apply KanTest.cancel_right
      (Extension.iso_test ((canonical L (replace ((readPositive F).pull L))).app (op x)))
    rw [← extract_comp]
    exact h (op x)
  exact KanTest.detect t (k x) (Probes.object_kan
    (derived_fibrant (F := L) (P := readPositive F) p) x)

def satisfies := Extension.objectwise ((totalUnit L).app F)

theorem satisfies_iff :
    satisfies L F ↔ (unit L (readPositive ((models W).obj F))).Weak := by
  unfold satisfies
  rw [total_factor,← density_iff L _ (fibrantValues F)]
  constructor
  · intro w i K k
    apply KanTest.cancel_left (first_weak F i) _ k
    rw [← extract_comp]
    exact w i
  intro w i K k
  erw [NatTrans.comp_app,extract_comp]
  exact KanTest.comp (first_weak F i) (w i) k

structure Computation : Prop where
  denseModel : Dense L ((models W).obj F)
  comparison : satisfies L F
  realized : ∀ i, Standard.Equivalence (((totalUnit L).app F).app i)

theorem compute (s : (unit L (readPositive ((models W).obj F))).Weak) :
    Computation L F :=
  let w := (satisfies_iff L F).mpr s
  ⟨dense L _ (fibrantValues F) s,w,fun i => Standard.of_test (w i)⟩

def replaceRestriction :
    (index L).op ⋙ F ⟶ positive (replace ((readPositive ((models W).obj F)).pull L)) :=
  (index L).op.whiskerLeft ((initial W).app F) ≫ insert L ((models W).obj F)

theorem replacement_weak : Extension.objectwise (replaceRestriction L F) := by
  intro i K k
  unfold replaceRestriction
  erw [NatTrans.comp_app,extract_comp]
  exact KanTest.comp (first_weak F ((index L).op.obj i))
    (inclusion_weak ((index L).op ⋙ (models W).obj F) i) k

theorem total_fac :
    (index L).op.whiskerLeft ((totalUnit L).app F) ≫
      counit L (replace ((readPositive ((models W).obj F)).pull L)) = replaceRestriction L F := by
  erw [total_factor,Functor.whiskerLeft_comp,Category.assoc,derived_fac]
  rfl

end Sites.Right
end
end WeakUnits.Geometry
