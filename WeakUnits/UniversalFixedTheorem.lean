module
public import WeakUnits.FixedBoundaryModels
public import WeakUnits.ThetaTower

@[expose] public section

/-! # Simultaneous lower-boundary recognition on every iterated wreath site -/
namespace WeakUnits.Theta.BoundaryTest
open Site Pasting
noncomputable section
variable {C D : Cat} {S : Support C} {T : Support D}
    {y : C.Obj} {z w : D.Obj}
/-- Lemma 6.1 on the tower of wreath sites. The comparison specifies
the inclusion on objects and arrows and the globes by suspension.
The pullback and the identification over the lower site are supplied
even before the Segal and truncation hypotheses are imposed. -/
theorem lemma_6_1 :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))) (i : ∀ n, Fun (C n) (C (n+1)))
      (g : ∀ n, (C n).Obj)
      (d : ∀ n, GlobeFaces (S (n+1)) ((i n).obj (g n)) (g (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form ⟨0,fun _ => (C n).pt⟩) ∧
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n X, (S (n+1)).size ((w n).form X) = Support.Wreath.size (S n) X) ∧
      (i 0).obj (C 0).pt = (C 1).pt ∧
      (∀ n X, (i (n+1)).obj ((w n).form X) = (w (n+1)).form ((i n).onShape X)) ∧
      (∀ n {X Y} (f : (C (n+1)).hom ((w n).form X) ((w n).form Y)),
        ∃ u : (C (n+2)).hom ((w (n+1)).form ((i n).onShape X))
          ((w (n+1)).form ((i n).onShape Y)),
          HEq ((i (n+1)).map f) u ∧ (w (n+1)).read u = (i n).onHom ((w n).read f)) ∧
      g 0 = (C 0).pt ∧ (∀ n, g (n+1) = (w n).form ⟨1,fun _ => g n⟩) ∧
      ∀ n, Realizes (S n) (S (n+1)) (i n) (d n) := by
  refine ⟨theta,Support.thetaSystem,coordinates,fun n => (Reduction.top n).i,
    fun n => (Collapse.topGlobe n).obj,fun n => (topRim n).toGlobeFaces,
    fun _ => rfl,trivial,fun _ => ⟨trivial,trivial⟩,fun _ => rfl,?_,fun _ _ => rfl,
    rfl,fun _ _ => rfl,?_,rfl,fun _ => rfl,realizes⟩
  · intro n
    cases n <;> rfl
  intro n X Y f
  exact ⟨(Reduction.top n).i.onHom f,HEq.rfl,rfl⟩

end
end WeakUnits.Theta.BoundaryTest
