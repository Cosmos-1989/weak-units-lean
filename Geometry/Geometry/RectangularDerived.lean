module
public import Geometry.NaturalRightUnit

@[expose] public section

/-! # Derived density on the positive and pure sites in every finite dimension -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive Sites
open Pasting (KanObject HEquiv)
namespace Sites.Right
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D} (L : Index V W) (F : PositiveDiagram W)

structure Dense : Prop where
  injective : Fibrant (Ran.replace ((readPositive F).pull L))
  replacement : Extension.objectwise (insert L F)
  comparison : Extension.objectwise ((naturalUnit L).app F)
  realized : ∀ i, Standard.Equivalence (((naturalUnit L).app F).app i)
  coherent : ∀ P, HEquiv (Ran.res L P (readPositive F))
  maps : ∀ P, RealizedEquivalence (Ran.res L P (readPositive F))

theorem dense (k : ∀ x, KanObject ((readPositive F).obj x))
    (s : (Ran.unit L (readPositive F)).Weak) : Dense L F := by
  have e : Extension.objectwise (derived L F) := density L F k s
  exact ⟨Ran.replaced (P := (readPositive F).pull L) (fun x => k (L.obj x)),
    inclusion_weak ((index L).op ⋙ F),e,fun i => Standard.of_test (e i),
    fun P => Ran.res_equiv L P s k,mapping L F k s⟩

end Sites.Right

open Rect

/-- The two intrinsic versions use the recursive spine and endpoint tests.
The last version derives the tests directly on a full Θ target. -/
theorem lemma_7_2 (n : ℕ) :
    (∀ F : PositiveDiagram (site n), (∀ x, KanObject ((readPositive F).obj x)) →
      SpinalOn n (Ran.ground (readPositive F)) → Right.Dense (rho n) F) ∧
    (∀ F : PositiveDiagram (PureSite.arrows n), (∀ x, KanObject ((readPositive F).obj x)) →
      PureSite.Spinal (readPositive F) → Right.Dense (PureSite.rectangles n) F) ∧
    ∀ {T : Pre (theta n)}, SegalFibrant (Support.thetaSystem n) T →
      Right.Dense (rho n) (positive (restrict (site n) T)) ∧
      Right.Dense (PureSite.rectangles n)
        (positive ((restrict (site n) T).pull (PureSite.incl n))) :=
  ⟨fun F k s => Right.dense _ F k (Ran.density_positive n s),
    fun F k s => Right.dense _ F k (PureSite.density s),
    fun h => ⟨Right.dense _ _ (Theta.Site.object_kan h.injective) (Ran.density n h),
      Right.dense _ _ (fun x => Theta.Site.object_kan h.injective x.val) (PureSite.from_full h)⟩⟩

end
end WeakUnits.Geometry
