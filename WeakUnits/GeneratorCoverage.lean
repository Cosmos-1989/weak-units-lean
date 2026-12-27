module
public import WeakUnits.RelativeEdgeClasses

@[expose] public section

/-! # Building simultaneous representatives from a family of edge evaluations -/
namespace WeakUnits.Theta
open Pasting (Simp Map Arrow)
open Pasting.Arc (atEnd)
noncomputable section

open Site
namespace Site.Globes
variable {C : Cat} {P : SetPre C} {A B E : Part P} {z : C.Obj} {U : Part (yo z)} {I : Type}
    {Y : Pre C} (D : Globes A B U I) (i : Below B E) (e : Fin 2 → (space E Y).obj 0)
    {R : I → Type} (r : ∀ j, R j → (Y.obj z).obj 1)

def Covers := ∀ j, Indexed.Hits (evaluate Y U) (cellEnds D (restricted i e) j)
    ((rim D Y j).app (fixed D i e)) (r j)

def Extends := ∀ t : ∀ j, R j, ∃ b : (space E Y).obj 1,
    (∀ l, atEnd b l = e l) ∧ (select Y (Below.trans D.old i)).app b = fixed D i e ∧
    ∀ j, (slot D Y j).app ((select Y i).app b) = r j (t j)

theorem readings (h : Extends D i e r) (t : ∀ j, R j) :
    ∃ b : (globalPaths D i e).obj 0, ∀ j, Indexed.underlying
      ((values D i e).app b j) = r j (t j) := by
  obtain ⟨b,s,u,m⟩ := h t
  refine ⟨PathRestriction.point b s u,fun j => ?_⟩
  exact (congrArg (fun x => (slot D Y j).app ((select Y i).app x))
    ((space E Y).ident b)).trans (m j)

def representativesOf (h : Covers D i e r) (l : Extends D i e r) :
    Representatives D i e where
  letters j := (atSlot D i e j).obj 0
  label _ t := t
  covers _ s := ⟨s,rfl⟩
  extend t := (readings D i e r l (fun j => (h j (t j)).choose)).choose
  generators t j := by
    let a := fun k => (h k (t k)).choose
    obtain ⟨s,p,c⟩ := (h j (t j)).choose_spec
    exact (congrArg (atSlot D i e j).cls
      (Indexed.underlying_inj (((readings D i e r l a).choose_spec j).trans p.symm))).trans c

theorem availableOf (h : Covers D i e r) (l : Extends D i e r)
    (u : ∀ j, Nonempty (R j)) (j) :
    Nonempty ((representativesOf D i e r h l).letters j) :=
  ⟨(values D i e).app (readings D i e r l (fun k => Classical.choice (u k))).choose j⟩

end Site.Globes

end
end WeakUnits.Theta
