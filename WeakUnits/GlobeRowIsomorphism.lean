module
public import WeakUnits.ProjectGlobeRow

@[expose] public section

/-! # Reading the full family and its recursively glued form are inverse -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

namespace Presentation
open Pasting.Over.Fields (Record)
variable {L : ∀ j, Reading (A.suspended.level (S.slot j))}
    (h : Based R) (B : ∀ j, Presentation R A.suspended (S.slot j) (L j))

theorem projectRow_onto (n) (z : (assemble A S L).cells.space.obj n) :
    ∃ v, (projectRow h B).app v = z := by
  let c (j) := (B j).onto n (z.item j)
  let d (j) := (c j).choose
  have u (j) : (B j).project.app (d j) = z.item j := (c j).choose_spec
  have e (j) {g} (l : R.system.globe g) (f : C.hom g (S.slot j)) (k : R.system.inert f) :
      (A.endpoint g).app ((d j).val l f k) = (A.adjacent S.len j).app z.key :=
    ((B j).outer (d j) l f k).trans ((congrArg (L j).cells.proj.app (u j)).trans (z.fits j))
  let r : Row R E S n :=
    ⟨z.key.item,d,fun j {_} l f k => congrArg (fun a : A.Pair n => a.left) (e j l f k),
      fun j {_} l f k => congrArg (fun a : A.Pair n => a.right) (e j l f k)⟩
  refine ⟨r.join,Record.ext (Record.ext ?_ r.vertexAt_join) ?_⟩
  · exact (congrArg (A.proj _).app (r.vertexAt_join 0)).trans (z.key.fits 0)
  intro j
  exact (congrArg (B j).project.app (r.strip_join j)).trans (u j)

theorem strip_read (R : Faces W) (E : Space W.step) {S : Shape C}
    (v : (E.obj S).obj n) (j : Fin S.len) :
    ((Assignment.read R.step E S).app v).strip j =
      (Assignment.read R (SpaceEdge E) (S.slot j)).app ((Boundary.atColumn E S j).app v) := by
  apply Assignment.ext
  intro g l f k
  exact ((E.comp (up f) (column S j) (up_mem (R.mem f k)) (Boundary.column_mem W S j) v).trans
    (Probes.action_eq E _ (R.step.mem _ (edge_inert k)) (up_column j f) v)).symm

theorem projectRow_read :
    (Assignment.read R.step E S).thenMap (projectRow h B) = (assemble A S L).read.map := by
  apply Pasting.Map.ext
  intro n v
  apply Record.ext
  · exact Record.ext (A.fixed (vertex S 0 (Nat.zero_le _)) (vertex_mem W _ _) v) (fun _ => rfl)
  intro j
  exact (congrArg (B j).project.app (strip_read R E v j)).trans
    (congrArg (fun f : Map (E.obj (susp (S.slot j))) (L j).cells.space => f.app
      ((Boundary.atColumn E S j).app v)) (B j).direct)

def next : Presentation R.step A S (assemble A S L) where
  project := projectRow h B
  one := projectRow_one h B
  onto := projectRow_onto h B
  outer t := t.outer A h
  direct := projectRow_read h B

end Presentation
end Globes
end
end WeakUnits.Theta.Positive
