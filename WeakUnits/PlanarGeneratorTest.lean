module
public import WeakUnits.InternalWireSupport

@[expose] public section

/-! # Reading nonempty input paths and full planar sides before adjoining any three-cells -/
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

namespace Plane
variable (P : Plane)

/-- Regard the two-skeleton as a tower with an empty last set of generators.
The extension at the last stage is the identity functor. -/
def lower : Computad where
  toPlane := P
  J := Empty
  c i := i.elim
  admissible := ⟨fun i => i.elim,fun i => i.elim⟩
  T := P.H
  k := Three.one P.H
  u i := i.elim
  space := ⟨fun i => i.elim,fun p _ _ =>
    ⟨p,Three.left _,fun i => i.elim,fun q e _ => (Three.left q).symm.trans e⟩⟩

def Wires (s : (cells 3 2).obj P.H) :=
  ∀ v, (P.lower.interpreted s).principal.val = Rewriting.Cell.ofPath v →
    v.steps ≠ [] ∧ ∀ i, i < v.src.length → ∀ j, ¬ Rewriting.Unused v.steps i j

theorem all_histories (s : (cells 3 2).obj P.H) : Full P.l P.m s ↔ P.Wires s :=
  P.lower.wire_test s

theorem has_history (s : (cells 3 2).obj P.H) :
    ∃ v, (P.lower.interpreted s).principal.val = Rewriting.Cell.ofPath v :=
  Rewriting.Cell.rep _

theorem history (s : (cells 3 2).obj P.H) {v}
    (e : (P.lower.interpreted s).principal.val = Rewriting.Cell.ofPath v) :
    Full P.l P.m s ↔ Rewriting.Full v.src v.steps :=
  (P.lower.support s).trans ((iff_of_eq (congrArg Rewriting.Bypass.Supported e)).trans
    (Rewriting.Bypass.supported_iff v))

def path (s : (cells 3 1).obj P.L) : P.lower.partitions.model.graph.Globe₁ :=
  P.lower.partitions.pathsIso.target.to.app (x := disk₁) ((globular 3 1).name s)

theorem empty (s : (cells 3 1).obj P.L) : Old 1 P.l s ↔ (P.path s).total.word = [] := by
  let W := P.lower.partitions
  let u : Cell disk₁ P.L := (globular 3 1).name s
  refine (old_name 1 P.l s).trans ?_
  refine (StrictTower.Computad.old_iff (x := disk₁) P.lower.tower.D P.l u).trans ?_
  exact (W.pathsIso.old (a := disk₁) u).symm.trans
    ((W.model.first.old_range (a := disk₁) (P.path s)).trans (Rewriting.Computad.HorizontalScreen.path_old
      (C := W.model) (P.path s)))

theorem nonempty (i : P.I) (e : Bool) : (P.path (P.b i e)).total.word ≠ [] :=
  fun h => P.positive.2 i e ((P.empty _).mpr h)

end Plane

end Internal
end
end WeakUnits.StrictTower.Globes
