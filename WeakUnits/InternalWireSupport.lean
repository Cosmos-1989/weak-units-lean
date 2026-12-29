module
public import WeakUnits.InternalComputad

@[expose] public section

/-! # The internal factor test agrees with the wire condition on every history -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad
open Rewriting.Computad.HorizontalScreen

variable {O E I J : Type} {A B C : Three.Obj}

namespace Internal
variable {L H T : Three.Obj}

open Rewriting.Computad.HorizontalScreen

theorem screen (W : Rewriting.FreeTower) (p : W.H.obj disk₂) :
    row.Full W.l W.m p ↔
      row.Full W.model.first.inc W.model.second.inc (W.planeIso.target.to.app p) := by
  let q := W.pathsIso.target
  let r := W.planeIso.target
  have e : W.l.seq q.to = W.model.first.inc := W.pathsIso.square
  have k : W.m.seq r.to = q.to.seq W.model.second.inc := W.planeIso.square
  refine ⟨GlobularTest.push_full q r e k,?_⟩
  intro h
  have a : W.model.first.inc.seq q.inv = W.l :=
    NatMap.ext fun s => (congrArg q.inv.app (congrArg (fun m => NatMap.app m s) e.symm)).trans
      (q.left _)
  have b : W.model.second.inc.seq r.inv = q.inv.seq W.m := by
    apply NatMap.ext
    intro x s
    have w : r.to.app (W.m.app (q.inv.app s)) = W.model.second.inc.app s :=
      (congrArg (fun t => NatMap.app t (q.inv.app s)) k).trans
        (congrArg W.model.second.inc.app (q.right s))
    exact (congrArg r.inv.app w.symm).trans (r.left _)
  exact (r.left p) ▸ GlobularTest.push_full q.symm r.symm a b h

namespace Computad
variable (P : Computad)

def interpreted (s : (cells 3 2).obj P.H) : P.partitions.model.Globe₂ :=
  P.partitions.planeIso.target.to.app (x := disk₂) ((globular 3 2).name s)

theorem support (s : (cells 3 2).obj P.H) :
    Full P.l P.m s ↔ Rewriting.Bypass.Supported (P.interpreted s).principal.val :=
  (Internal.full_iff P.tower.D P.tower.l P.m s).trans
    ((StrictTower.Computad.full_iff P.tower.D P.tower.l P.m ((globular 3 2).name s)).trans
      ((screen P.partitions ((globular 3 2).name s)).trans
        (Rewriting.Computad.HorizontalScreen.full_iff (P.interpreted s))))

theorem wire_test (s : (cells 3 2).obj P.H) :
    Full P.l P.m s ↔ ∀ v, (P.interpreted s).principal.val = Rewriting.Cell.ofPath v →
      v.steps ≠ [] ∧ ∀ i, i < v.src.length → ∀ j, ¬ Rewriting.Unused v.steps i j := by
  rw [P.support]
  constructor
  · intro h v e
    exact (Rewriting.Bypass.supported_iff v).mp (e ▸ h)
  intro h
  obtain ⟨v,e⟩ := Rewriting.Cell.rep (P.interpreted s).principal.val
  exact e.symm ▸ (Rewriting.Bypass.supported_iff v).mpr (h v e)

end Computad

end Internal
end
end WeakUnits.StrictTower.Globes
