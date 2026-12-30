module
public import WeakUnits.GeneratorLiftTest
public import WeakUnits.StrictGeneratorMaps
public import WeakUnits.LiftedOrders
public import WeakUnits.FreeSubdivisionTest
public import WeakUnits.FreeCollapseTest

@[expose] public section

/-! # Generator-preserving maps lift all active decompositions -/
namespace WeakUnits.Theta.GlobularTest
open Site Collapse Rewriting.Computad Rewriting.FreeTower
noncomputable section
def FreeComputad.asTower (P : FreeComputad HorizontalScreen.row faces₁ faces₂ faces₃) :
    Rewriting.FreeTower :=
  ⟨P.O,P.E,P.I,P.J,P.a,P.L,P.l,P.t,P.paths,P.b,P.pos,P.H,P.m,P.s,P.plane,
    P.c,P.adm,P.T,P.k,P.v,P.space⟩

theorem keeps_names {P Q : FreeComputad HorizontalScreen.row faces₁ faces₂ faces₃}
    {F : NatMap P.T Q.T} (p : TakesNames P Q F) :
    ∃ m : Names P.asTower Q.asTower, Keeps m F := by
  obtain ⟨o,a⟩ := Classical.axiomOfChoice p.1
  obtain ⟨v,b⟩ := Classical.axiomOfChoice p.2.1
  obtain ⟨w,c⟩ := Classical.axiomOfChoice p.2.2.1
  obtain ⟨z,d⟩ := Classical.axiomOfChoice p.2.2.2
  refine ⟨⟨o,v,w,z⟩,?_,b,c,d⟩
  apply StrictTower.Globes.Internal.Computad.point_test
  exact a

theorem unique_lifts : UniqueLifts HorizontalScreen.row faces₁ faces₂ faces₃ := by
  intro P Q F p
  obtain ⟨_,k⟩ := keeps_names p
  refine ⟨?_,?_⟩
  · intro x y u e r s g
    obtain ⟨t,j,l⟩ := k.active r u e s g
    exact ⟨t,j,fun z m n => l z ⟨m,n⟩⟩
  intro x t
  exact ⟨fun a => NerveStep.Pulls.reduced k.active t a, Expansion.reflects (p := F)⟩

/-- Pasting and unique lifting use the same globe faces and
three-column test, uniformly for all the free computads. -/
theorem generator_lifting :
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
        (r : ThreeColumns (w 3) x), Tower r d f g ∧ UniqueLifts r d f g := by
  exact ⟨theta,Support.thetaSystem,coordinates,fun _ => rfl,trivial,
    fun _ => ⟨trivial,trivial⟩,fun _ => rfl,faces₁,faces₂,faces₃,
    HorizontalScreen.row,Rewriting.IntrinsicTower.tower,unique_lifts⟩

end
end WeakUnits.Theta.GlobularTest
