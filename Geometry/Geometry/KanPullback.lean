module
public import Geometry.SmallKanFibrations
public import WeakUnits.CartesianFibres
public import WeakUnits.LimitLifting
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

@[expose] public section

/-! # Reading the simplicial pullback square on strict fibres -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
namespace Small.Pullbacks
open Pasting
variable {X Y A B : SSet.{0}} {f : X ⟶ Y} {a : X ⟶ A} {b : Y ⟶ B} {g : A ⟶ B}

theorem comm (w : f ≫ b = a ≫ g) {n : ℕ} (x : (fromSet X).obj n) :
    (extract b).app ((extract f).app x) = (extract g).app ((extract a).app x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋n⦌)) x

theorem to_fork (w : IsPullback f a b g) :
    TrivialFibration (Fork.pair (extract f) (extract a) (comm w.w)) := by
  apply TrivialFibration.of_bijective
  · intro n x y h
    exact Limits.Types.ext_of_isPullback (w.app (op ⦋n⦌)) (congrArg Fork.Pair.fst h)
      (congrArg Fork.Pair.snd h)
  intro n z
  obtain ⟨u,v,s⟩ := Limits.Types.exists_of_isPullback (w.app (op ⦋n⦌)) z.fst z.snd z.meet
  exact ⟨u,Fork.Pair.ext v s⟩

theorem fib (w : IsPullback f a b g) (r : KanFibration (extract b)) :
    KanFibration (extract a) :=
  Bar.Diagram.NatMap.kan_seq (Pasting.TrivialFibration.kan (to_fork w))
    (Pasting.MappingPath.right_kan r (q := extract g))

theorem on_fibres (w : IsPullback f a b g) (r : KanFibration (extract b))
    (k : KanObject (fromSet A)) :
    Over.Cartesian (extract a) (extract b) (comm w.w) :=
  (Over.cartesian_iff _ _ _ (fib w r) r k).mpr (HEquiv.of_trivial (to_fork w))

end Small.Pullbacks
end
end WeakUnits.Geometry
