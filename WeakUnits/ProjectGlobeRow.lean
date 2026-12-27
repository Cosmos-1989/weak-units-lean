module
public import WeakUnits.AssembleGlobeRow

@[expose] public section

/-! # Consecutive columns share their outer boundary -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

def Based (R : Faces W) := ∀ x, ∃ f : C.hom C.pt x, R.system.inert f

theorem based (d : Nat) : Based (levels d) := by
  cases d with
  | zero =>
    intro x
    obtain rfl : x = (theta 0).pt := Subsingleton.elim (α := Unit) _ _
    exact ⟨_,(levels 0).system.inert_id _⟩
  | succ d =>
    intro x
    exact ⟨vertex x 0 (Nat.zero_le _),vertex_inert _ _ _⟩

namespace Assignment
variable (A) (t : Assignment R.step E S n) (h : Based R)

include h in
theorem common (i : Fin (S.len+1)) :
    (A.proj (pt C)).app (t.vertexAt i) = (A.proj (pt C)).app (t.vertexAt 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    obtain ⟨p,k⟩ := h (S.slot j)
    let a := (t.strip j).val R.origin p k
    exact (congrArg (A.proj _).app (t.right j R.origin p k).symm).trans
      ((A.fixed (target C.pt) (vertex_mem W _ _) a).trans
        ((A.fixed (Strings.source C.pt) (vertex_mem W _ _) a).symm.trans
          ((congrArg (A.proj _).app (t.left j R.origin p k)).trans ih)))

include h in
theorem outer {D} (l : R.step.system.globe D) (f : (wreath C).hom D S)
    (u : R.step.system.inert f) :
    (A.proj D).app (t.val l f u) = (A.proj (pt C)).app (t.vertexAt 0) := by
  rcases globe_cases (S := R.system) D l with rfl|⟨x,c,rfl⟩
  · let i : Fin (S.len+1) := ⟨(Hom.outer f).first,Nat.lt_succ_of_le ((Hom.outer f).bound _ _)⟩
    refine Eq.trans ?_ (t.common A h i)
    exact congrArg (A.proj _).app (t.at_eq (point_repr f))
  obtain ⟨j,p,k,rfl⟩ := inert_single R.system u
  exact (A.fixed (Strings.source _) (vertex_mem W _ _) ((t.strip j).val c p k)).symm.trans
    ((congrArg (A.proj _).app (t.left j c p k)).trans (t.common A h j.castSucc))

def joints (h : Based R) : (A.key S.len).space.obj n :=
  ⟨(A.proj _).app (t.vertexAt 0),t.vertexAt,t.common A h⟩

end Assignment

namespace Presentation
open Pasting.Over.Fields (Record)
variable {L : ∀ j, Reading (A.suspended.level (S.slot j))}
    (h : Based R) (B : ∀ j, Presentation R A.suspended (S.slot j) (L j))

include B h in
theorem meeting (t : Assignment R.step E S n) (j : Fin S.len) :
    (L j).cells.proj.app ((B j).project.app (t.strip j)) =
      (A.adjacent S.len j).app (t.joints A h) := by
  obtain ⟨f,k⟩ := h (S.slot j)
  exact ((B j).outer (t.strip j) R.origin f k).symm.trans
    (Boundary.Pair.ext (A := A) (t.left j R.origin f k) (t.right j R.origin f k))

def projectRow : Map (Assignment.data R.step E S) (assemble A S L).cells.space where
  app t := ⟨t.joints A h,fun j => (B j).project.app (t.strip j),meeting h B t⟩
  natural u t := Record.ext (Record.ext ((A.proj _).natural u (t.vertexAt 0))
    (fun _ => rfl)) (fun j => (B j).project.natural u (t.strip j))

theorem projectRow_one (n) : Function.Injective (@(projectRow h B).app n) := by
  intro s t e
  apply Assignment.separate
  · exact fun i => congrArg (fun z : (assemble A S L).cells.space.obj n => z.key.item i) e
  exact fun j => (B j).one n (congrArg (fun z : (assemble A S L).cells.space.obj n => z.item j) e)

end Presentation

end Globes
end
end WeakUnits.Theta.Positive
