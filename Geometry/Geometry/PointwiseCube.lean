module
public import Geometry.ProperPullbackCube

@[expose] public section

/-! # Pointwise change of three inputs of a pullback of presheaves -/
namespace WeakUnits.Geometry.Sites.Evaluation
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Presented (fibrantDiagrams)
noncomputable section
local instance modelForPointwiseCube : ModelCategory SSet.{0} := KanQuillen.model
variable {I : Theta.Cat} {F E A B F' E' A' B' : Full I}
  {i : F ⟶ E} {f : F ⟶ A} {p : E ⟶ B} {j : A ⟶ B}
  {i' : F' ⟶ E'} {f' : F' ⟶ A'} {p' : E' ⟶ B'} {j' : A' ⟶ B'}

theorem stable (I : Theta.Cat) : letI := Recognition.model (fibrantDiagrams I)
    ProperPullbacks.Stable (Full I) := fun w k h => injective w.flip k h

theorem pointwise_cube (w : IsPullback i f p j) (w' : IsPullback i' f' p' j')
    {m : F ⟶ F'} {u : E ⟶ E'} {y : A ⟶ A'} {t : B ⟶ B'}
    (a : m ≫ i' = i ≫ u) (b : m ≫ f' = f ≫ y)
    (c : u ≫ p' = p ≫ t) (d : j ≫ t = y ≫ j') (P : Presented I) :
    letI := Recognition.model P
    Fibration p → Fibration p' → pointwise I u → pointwise I y → pointwise I t →
    pointwise I m := by
  let := Recognition.model P
  intro k k' hu hy ht x
  refine (KanQuillen.weak _).mp (ProperPullbacks.cube
    (fun w h e => KanQuillen.right_proper w.flip e h) (w.app x) (w'.app x)
    (m := m.app x) (u := u.app x) (y := y.app x) (t := t.app x)
    (NatTrans.congr_app a x) (NatTrans.congr_app b x)
    (NatTrans.congr_app c x) (NatTrans.congr_app d x)
    (evaluated P p x k) (evaluated P p' x k') ((KanQuillen.weak _).mpr (hu x))
    ((KanQuillen.weak _).mpr (hy x)) ((KanQuillen.weak _).mpr (ht x)))

end
end WeakUnits.Geometry.Sites.Evaluation
