module
public import Geometry.KanPullback

@[expose] public section

/-! # Homotopy invariance of strict simplicial pullbacks along fibrations -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
namespace Small.Pullbacks
open Pasting
variable {X Y A B : SSet.{0}} {f : X ⟶ Y} {a : X ⟶ A} {b : Y ⟶ B} {g : A ⟶ B}

variable {X' Y' A' B' : SSet.{0}} {f' : X' ⟶ Y'} {a' : X' ⟶ A'}
  {b' : Y' ⟶ B'} {g' : A' ⟶ B'}
  {u : X ⟶ X'} {i : Y ⟶ Y'} {j : A ⟶ A'} {k : B ⟶ B'}

theorem invariant (w : IsPullback f a b g) (v : IsPullback f' a' b' g')
    (r : KanFibration (extract b)) (s : KanFibration (extract b'))
    (ha : KanObject (fromSet A)) (ha' : KanObject (fromSet A'))
    (hb : KanObject (fromSet B)) (hb' : KanObject (fromSet B'))
    (p : u ≫ f' = f ≫ i) (q : u ≫ a' = a ≫ j)
    (m : i ≫ b' = b ≫ k) (n : g ≫ k = j ≫ g')
    (hi : HEquiv (extract i)) (hj : HEquiv (extract j)) (hk : HEquiv (extract k)) :
    HEquiv (extract u) := by
  apply MappingPath.by_fibres (extract a) (extract a') (comm q)
    (fib w r) (fib v s) ha ha' hj
  intro x
  have e := Over.equiv (extract b) (extract b') (comm m) (comm n x)
    r s hb hb' hi hk
  have left := on_fibres w r ha x
  have right := on_fibres v s ha' ((extract j).app x)
  apply HEquiv.cancel_right right
  have k₁ := left.comp e
  convert k₁ using 1
  exact Pasting.Map.ext fun t => Subtype.ext (comm p t.val)

end Small.Pullbacks
end
end WeakUnits.Geometry
