module
public import WeakUnits.GlobeAssignments

@[expose] public section

/-! # Splitting compatible globe families into their columns -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

open Pasting.Over.Fields (Record)

namespace Assignment

theorem upward {p : C.hom g b} (k : R.system.inert p) : R.step.system.inert (up p) :=
  (single p) ▸ (show R.step.system.inert (edge (X := susp b) (0 : Fin 1) p) from edge_inert k)

variable (t : Assignment R.step E S n)

def vertexAt (i : Fin (S.len+1)) : (Boundary.tip E).obj n :=
  t.val (pt_globe _) (vertex S i.val (Nat.le_of_lt_succ i.isLt)) (vertex_inert _ _ _)

def strip (j : Fin S.len) : Assignment R (SpaceEdge E) (S.slot j) n where
  val l f k := t.val (edge_globe l) (edge j f) (edge_inert k)
  compat l h p f u v :=
    (t.compat (edge_globe l) (edge_globe h) (up p) (edge j f) (upward u) (edge_inert v)).trans
      (t.at_eq (up_edge p j f))

theorem left (j : Fin S.len) (h : R.system.globe g) (f : C.hom g (S.slot j))
    (k : R.system.inert f) :
    (E.act (Strings.source g) (vertex_mem W _ _)).app ((t.strip j).val h f k) =
      t.vertexAt j.castSucc :=
  (t.compat (edge_globe h) (pt_globe _) (Strings.source g) (edge j f)
    (vertex_inert _ _ _) (edge_inert k)).trans (t.at_eq (edge_left j f))

theorem right (j : Fin S.len) (h : R.system.globe g) (f : C.hom g (S.slot j))
    (k : R.system.inert f) :
    (E.act (target g) (vertex_mem W _ _)).app ((t.strip j).val h f k) =
      t.vertexAt j.succ :=
  (t.compat (edge_globe h) (pt_globe _) (target g) (edge j f)
    (vertex_inert _ _ _) (edge_inert k)).trans (t.at_eq (edge_right j f))

theorem separate {s t : Assignment R.step E S n}
    (e : ∀ i, s.vertexAt i = t.vertexAt i) (l : ∀ j, s.strip j = t.strip j) : s = t := by
  apply ext
  intro B h f k
  rcases globe_cases (S := R.system) B h with rfl|⟨x,w,rfl⟩
  · refine (s.at_eq (v := vertex_inert _ _ _) (point_repr f)).trans ?_
    exact (e ⟨Hom.outer f |>.first,Nat.lt_succ_of_le ((Hom.outer f).bound _ _)⟩).trans
      (t.at_eq (point_repr f).symm)
  obtain ⟨j,g,p,rfl⟩ := inert_single R.system k
  exact congrArg (fun z : Assignment R (SpaceEdge E) (S.slot j) n => z.val w g p) (l j)

end Assignment

end Globes
end
end WeakUnits.Theta.Positive
