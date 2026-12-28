module
public import WeakUnits.MixedStrings

@[expose] public section

variable {width : Nat}

/-! # Object names, marks and hom labels after collecting factors -/
namespace WeakUnits.Cells.Native.Labels
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Disks (globes)
open Realization (insert realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
open Arrays (LayerTest)
noncomputable section
namespace Mixed
variable {I : Type} {d n : Nat} {h : d < width}

open Assembly (stable productMap productMarks)
open Outer (CompleteSegal)
open Family.Mark (UnitPath)

variable (r : I → Piece h n)


def marks : FamilyOf (n := n+1) (extend h (collect r)) :=
  fun i => ((r i).F (r i).a).pull (projection r i)

abbrev target (i : I) := (r i).test.target (r i).a

def label (i : I) : Mor ((extend h (collect r)).space i)
    (restrict (site (n+1)) (target r i)) :=
  (projection r i).seq ((r i).test.label (r i).a)

theorem dense : Joint.Dense (label r) := by
  intro i
  exact (r i).test.dense (r i).a

theorem complete (i : I) : CompleteSegal (target r i) :=
  (r i).test.complete _

theorem valid (i : I) : ((marks r i).valid (target r i)).has (label r i).plain :=
  fun j _ t => (r i).test.valid (r i).a j _ t

theorem represents : Joint.Represents (label r) (marks r) := by
  intro i a
  obtain ⟨t,v,w⟩ := (r i).test.represents (r i).a a
  exact ⟨t,v,w⟩

theorem marks_down (b : (objects r).Ends) :
    down (marks r) b = down (r b.wall).F (wall r b) := rfl

theorem hom_label (b : (objects r).Ends) :
    Joint.individual (label r) b = (r b.wall).test.homLabel (wall r b) := rfl

def innerMap (b : (objects r).Ends) :
    Transform (realize (down (marks r) b)) (room b (label r b.wall)) :=
  (r b.wall).test.compare (wall r b)

theorem inner_equiv (b : (objects r).Ends) : Pointwise (innerMap r b) :=
  (r b.wall).test.comparison (wall r b)

theorem inner_square (b : (objects r).Ends) :
    (insert (down (marks r) b)).seq (arrow (site n) (innerMap r b)) =
      Joint.individual (label r) b :=
  (r b.wall).test.labelled (wall r b)

theorem innerStable (g : ProductCompatible (down (marks r))) :
    stable (down (marks r)) (Joint.individual (label r)) :=
  (Assembly.stable_comparison (down (marks r)) (Joint.individual (label r))
    (fun b => Labels.complete b (label r b.wall) (complete r b.wall)) (innerMap r)
    (inner_equiv r) (inner_square r)).mp g

theorem together (g : ProductCompatible (down (marks r))) :
    stable (marks r) (label r) :=
  Joint.step (label r) (complete r) (valid r) (dense r) (represents r) (innerStable r g)

end Mixed
end
end WeakUnits.Cells.Native.Labels
