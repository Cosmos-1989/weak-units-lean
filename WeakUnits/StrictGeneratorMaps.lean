module
public import WeakUnits.StrictNamedObjects

@[expose] public section

/-! # Strict maps preserving the generating families act cartesianly -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
open Rewriting.FreeTower
noncomputable section
variable {P Q R : Internal.Computad} {F : Three.Hom P.T Q.T}
theorem point_test {I : Type} {X : SetPre (theta 4)}
    {p q : NatMap (Site.discrete (theta 4) I) X}
    (h : ∀ t, p.app (x := disk₀) t = q.app t) : p = q := by
  apply NatMap.ext
  intro x t
  let a := (theta 4).last x
  exact (p.natural a t).trans ((congrArg (X.res a) (h t)).trans (q.natural a t).symm)

theorem Preserves.names (h : Preserves P Q F) :
    ∃ m : Names P.partitions Q.partitions, Keeps m (test.map F) := by
  obtain ⟨o,r⟩ := Classical.axiomOfChoice h.point
  obtain ⟨a,s⟩ := Classical.axiomOfChoice h.edge
  obtain ⟨b,t⟩ := Classical.axiomOfChoice h.face
  obtain ⟨c,u⟩ := Classical.axiomOfChoice h.block
  refine ⟨⟨o,a,b,c⟩,?_,?_,?_,?_⟩
  · apply point_test
    intro i
    have e := congrArg (globular 3 0).name (r i)
    exact (congrArg (fun z => Three.mul z F) (P.at_point i).symm).trans
      (((globular 3 0).natural_name _ _).symm.trans (e.trans (Q.at_point _)))
  · intro i
    have e := congrArg (globular 3 1).name (s i)
    exact (congrArg (fun z => Three.mul z F) (P.at_edge i).symm).trans
      (((globular 3 1).natural_name _ _).symm.trans (e.trans (Q.at_edge _)))
  · intro i
    have e := congrArg (globular 3 2).name (t i)
    exact (congrArg (fun z => Three.mul z F) (P.at_face i).symm).trans
      (((globular 3 2).natural_name _ _).symm.trans (e.trans (Q.at_face _)))
  intro i
  exact ((globular 3 3).natural_name _ _).symm.trans (congrArg (globular 3 3).name (u i))

theorem Preserves.ambient (h : Preserves P Q F) : NerveStep.Pulls (test.map F) := by
  obtain ⟨_,w⟩ := h.names
  intro x t
  exact w.active t

end
end WeakUnits.StrictTower.Globes.Internal.Computad
