module
public import Geometry.NaturalEquivalenceEdges

@[expose] public section

/-! # Definition 7.1 using equivalences in the localization of complete Theta spaces -/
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

theorem homComplete (U : Tower w A.next n) (x y : A.X a) :
    Outer.CompleteSegal (Coherent.H U x y) := Realization.complete _

structure Criterion (D : Binary h U a) (p : U.layer.X (bd x x)) : Prop where
  idempotent : Idempotent (U := U) (x := x) h p
  left : ∀ y : A.X a, Inverted (homComplete U x y) (homComplete U x y) (Coherent.left D p y)
  right : ∀ y : A.X a, Inverted (homComplete U y x) (homComplete U y x) (Coherent.right D p y)

theorem intrinsic (r : U.Recursive) (p : U.layer.X (bd x x)) :
    Criterion D p ↔ WeakUnit D p := by
  rw [← Coherent.criterion]
  constructor
  · intro e
    exact ⟨(Units.idem_iff r).mp e.idempotent,
      fun y => (inverse_iff _ _ _).mp (e.left y),
      fun y => (inverse_iff _ _ _).mp (e.right y)⟩
  rintro ⟨v,l,t⟩
  exact ⟨(Units.idem_iff r).mpr v,fun y => (inverse_iff _ _ _).mpr (l y),
    fun y => (inverse_iff _ _ _).mpr (t y)⟩

theorem definition_7_1 :
    Functorial (step h A U) ↔ Functorial U ∧
      (∀ a (x y z : A.X a), Preserves (comp h U x y z)) ∧
      ∀ a (D : Binary h U a) (x : A.X a), ∃ p : Cells.Hom U.layer x x, Criterion D p := by
  rw [Tensor.definition_7_1]
  exact and_congr_right fun r => and_congr Iff.rfl
    (forall_congr' fun _ => forall_congr' fun b => forall_congr' fun _ =>
      exists_congr fun p => (intrinsic b ((functorial_iff _).mp r) p).symm)

end
end WeakUnits.Geometry.Units.Local
