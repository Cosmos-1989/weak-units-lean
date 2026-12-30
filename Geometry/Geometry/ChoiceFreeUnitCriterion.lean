module
public import Geometry.LocalizedMultiplicationChoices

@[expose] public section

/-! # Weak units via all choices of realized hom composition -/
namespace WeakUnits.Geometry.Units.Local
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open Categories (Base weak)
open Sites (simplicial transform pointwise_fibrant)
open Sites.Presented (completeTheta allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit intoHo exact_marks iso_edge saturated_presheaves)
variable {n : ℕ} {M N : Pre (theta n)}
variable {B : Type} {d w : ℕ} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Coherent (H Choices)
open RealizedProduct (underlying fixed)

def Across (D : Binary h U a) (p : U.layer.X (bd x x)) : Prop :=
  Units.Idempotent (U := U) (x := x) h p ∧
  (∀ (y : A.X a) (z : (Choices D x x y).obj 0),
    Inverted (homComplete U x y) (homComplete U x y)
      ((insertLeft U p y).thenMap (underlying z))) ∧
  ∀ (y : A.X a) (z : (Choices D y x x).obj 0),
    Inverted (homComplete U y x) (homComplete U y x)
      ((insertRight U p y).thenMap (underlying z))

theorem weak_iff (r : U.Recursive) (p : U.layer.X (bd x x)) :
    Across D p ↔ WeakUnit D p := by
  rw [← intrinsic D r p]
  constructor
  · rintro ⟨e,l,t⟩
    exact ⟨e,fun y => (left_iff D p y (Coherent.realizes D x x y).choose).mp (l y _),
      fun y => (right_iff D p y (Coherent.realizes D y x x).choose).mp (t y _)⟩
  intro w
  exact ⟨w.idempotent,fun y z => (left_iff D p y z).mpr (w.left y),
    fun y z => (right_iff D p y z).mpr (w.right y)⟩

theorem marking (r : (step h A U).Recursive) (p : U.layer.X (bd x x)) :
    Across D p ↔ UnitCell h U p :=
  (weak_iff D r.tail p).trans (Tensor.weak_iff r D p)

theorem binary_independence (r : U.Recursive) (E : Binary h U a)
    (p : U.layer.X (bd x x)) : Across D p ↔ Across E p :=
  (weak_iff D r p).trans ((compare_units r D E p).trans (weak_iff E r p).symm)

end
end WeakUnits.Geometry.Units.Local
