module
public import Geometry.SimplicialPushoutProduct
public import WeakUnits.KanMonos

@[expose] public section

/-! # Acyclicity of the corner when either factor is a trivial cofibration -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PushoutProduct
open Entire
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L)

variable (P : Presented I)
theorem left (h : Mono u) (k : Mono i) (e : P.tested u) : P.tested (corner u i) := by
  apply (P.read_test _).mpr
  intro T f
  exact Pasting.HEquiv.of_trivial (Frame.enriched (readMap u) (extract i)
    ((mono_iff _).mp h) (mono_parameter i k) (P.theory.fibrant f)
    (P.theory.local_trivial ((mono_iff u).mp h) ((P.read_test _).mp e) f))

theorem right_pointwise (k : Mono i) (e : Small.weak i) : pointwise I (corner u i) := by
  apply (pointwise_iff _).mpr
  intro x
  apply (Pasting.weakMap_iff _).mpr
  exact Pasting.KanTest.of_extension ((mono_iff _).mp (monic u i) x)
    (Box.local_right (Entire.asMor (readMap u)) (extract i)
      (Pasting.KanTest.vertical ((Small.weak_iff i).mp e) (mono_parameter i k)) x)

theorem right (k : Mono i) (e : Small.weak i) : P.tested (corner u i) :=
  P.inverts_pointwise _ (right_pointwise u i k e)

end PushoutProduct
end
end WeakUnits.Geometry.Sites
