module
public import WeakUnits.IntrinsicPasting

@[expose] public section

/-! # Pasting on iterated wreath categories -/
namespace WeakUnits.Theta.GlobularTest
open Rewriting.Computad
/-- Theorem 1.3. Starting at a point, take the iterated wreath
categories with their active and inert maps. In dimension four
use the ordinary globes and the three-column test for fullness. -/
theorem theorem_1_3 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g := by
  exact ⟨theta,Support.thetaSystem,coordinates,fun _ => rfl,trivial,
    fun _ => ⟨trivial,trivial⟩,fun _ => rfl,faces₁,faces₂,faces₃,
    HorizontalScreen.row,Rewriting.IntrinsicTower.tower⟩

end WeakUnits.Theta.GlobularTest
