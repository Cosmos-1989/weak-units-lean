module
public import WeakUnits.DeletionTestTheorem

@[expose] public section

/-! # Collapse for the same free extensions as in the pasting theorem -/

namespace WeakUnits.Theta.GlobularTest
open Rewriting.Computad
/-- Lemma 5.2 on the same Θ₄ as all three pasting assertions.
The size of a globe is determined by the dimension of the suspension. -/
theorem lemma_5_2 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n x, (S (n+1)).size (susp n x) = (S n).size x + 1) ∧
      (∀ n {x y} (p : (C n).hom x y), Split p → UniversalQuotient (S n) (Site.yo y) p p) ∧
      (∀ n X, (S (n+1)).size ((w n).form X) = Support.Wreath.size (S n) X) ∧
      (∀ n, DeletionTest (S n)) ∧
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g ∧ FreeReductions r d f g := by
  refine ⟨theta,Support.thetaSystem,coordinates,fun _ => rfl,trivial,
    fun _ => ⟨trivial,trivial⟩,fun _ => rfl,?_,?_,all_quotients,fun _ _ => rfl,elementary,
    faces₁,faces₂,faces₃,
    HorizontalScreen.row,Rewriting.IntrinsicTower.tower,?_⟩
  · intro n
    cases n <;> rfl
  · intro n x
    change 1 + (0 + (Support.thetaSystem n).size x) = (Support.thetaSystem n).size x + 1
    omega
  intro O E I J a L l t v b j H m s g c u T k p h
  let X : Rewriting.FreeTower := ⟨O,E,I,J,a,L,l,t,v,b,j,H,m,s,g,c,u,T,k,p,h⟩
  exact ⟨reductions X.effective₁_four,reductions X.effective₂_four,reductions X.effective₃_four⟩

end WeakUnits.Theta.GlobularTest
