module
public import WeakUnits.PlaneCharts

@[expose] public section

/-! # The two free extensions realizing a positive two-computad -/
namespace WeakUnits.StrictTower.Globes.Planes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Rewriting.Computad
noncomputable section
variable {A B : Two.Obj} {I : Type} {R : Rewriting.Rules}
    {Z : Rewriting.Three R} {D : Rewriting.Computad Z}

variable (D : Rewriting.Computad Z)

def points : Chart (Site.discrete (theta 2) D.graph.Obj) :=
  chart _ (fun x => theta_constant 2 x _)

def wires : Chart (D.graph.nerve₁.pull (Reduction.top 1).r) :=
  chart _ (Reduction.raise_strict (Interval.ordinary_strict D.graph.paths))

def tiles : Chart D.nerve₂ := chart _ D.strict₂

def edgeMap : Two.Hom (points D).obj (wires D).obj := (points D).map (wires D) D.first.inc
def tileMap : Two.Hom (wires D).obj (tiles D).obj := (wires D).map (tiles D) D.second.inc

def node (i : D.graph.Obj) := (points D).cell 0 i
def path (p : D.graph.Globe₁) := (wires D).cell 1 p
def grid (p : D.Globe₂) := (tiles D).cell 2 p

theorem free_paths :
    Generated (n := 2) 0 (edgeMap D) (fun i => path D (D.graph.letter₁ i))
      (fun i e => node D (if e then D.graph.dst i else D.graph.src i)) := by
  have h := D.free_first
  rw [show D.first.generator = D.graph.letter₁ from funext D.edge_generator] at h
  exact edgeData.forward ((points D).adjoins (wires D) D.first.inc h)

theorem free_tiles :
    Generated (n := 2) 1 (tileMap D) (fun i => grid D (D.letter₂ i))
      (fun i e => path D (D.box_end i e)) := by
  have h := D.free_second
  rw [show D.second.generator = D.letter₂ from funext D.box_generator] at h
  exact boxData.forward ((wires D).adjoins (tiles D) D.second.inc h)

theorem path_injective : Function.Injective (path D) := by
  intro p q h
  exact ((wires D).label_cell 1 p).symm.trans ((congrArg ((wires D).label 1) h).trans
    ((wires D).label_cell 1 q))

theorem from_point (p : D.graph.Globe₁) :
    (∃ a, (cells 2 1).map (edgeMap D) a = path D p) ↔ p.total.word = [] := by
  rw [← HorizontalScreen.path_old (C := D)]
  have w (i : D.graph.Obj) :
      (cells 2 1).map (edgeMap D) ((points D).cell 1 i) =
      path D (D.first.inc.app (x := disk₁) i) :=
    ((globular 2 1).post _ _).symm.trans
      (congrArg (globular 2 1).read ((points D).natural (wires D) D.first.inc (u := disk₁) i))
  constructor
  · rintro ⟨a,rfl'⟩
    refine ⟨(points D).label 1 a,path_injective D ?_⟩
    exact (w _).symm.trans ((congrArg ((cells 2 1).map (edgeMap D))
      ((points D).cell_label 1 a)).trans rfl')
  rintro ⟨a,rfl⟩
  exact ⟨_,w a⟩

theorem positive (i : R.Box) (e : Bool) :
    ¬ ∃ a, (cells 2 1).map (edgeMap D) a = path D (D.box_end i e) := by
  rw [from_point,D.box_words]
  cases e
  · exact R.positive i
  exact R.coPositive i

end
end WeakUnits.StrictTower.Globes.Planes
