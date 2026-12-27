module
public import WeakUnits.GeneratorValues

@[expose] public section

/-! # Transport of the prescribed edges at the original generators -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

variable {G K L : U.Ends → Type}

namespace Values
variable (v : Values U Y)

variable (a : Domain G) (f : v.Assignment G) (w : a.terms.New)

abbrev lowerPath (g : (space ((v.problem a f).base w) Y).obj 1) :=
  (select Y ((v.problem a f).globes w).old).app g

def Along (q : Alphabet.Word (two G)) (l : (space (Base G) Y).obj 1) :=
  Joins (evaluate Y boundary) (rimAt q l) (v.point f q 0) (v.point f q 1)

theorem original_edge (g : (space ((v.problem a f).base w) Y).obj 1)
    (h : (v.problem a f).Input w g) (i : Slot a w) : v.Along f i.val (v.lowerPath a f w g) := by
  apply (v.runs_iff a f w _ i).mp
  let D := (v.problem a f).globes w
  have e (j : Fin 2) : atEnd ((Globes.slot D Y i).app g) j = Globes.cellEnds D
      (v.coreEnds a f w) i j :=
    congrArg (Globes.slot D Y i).app (h j).symm
  exact ⟨_,e 0,e 1,Globes.square D g i⟩

theorem forward_edge (u b : Subst G K) (t : v.Assignment K) (q : Alphabet.Word (two G))
    (e : ∀ j, v.point t (b.word q) j = v.point f q j)
    {l : (space (Base G) Y).obj 1} (p : v.Along f q l) :
    v.Along t (b.word q) (move u l) := by
  unfold Along
  rw [e,e,rim_move]
  exact p

theorem mark_edge (g : (space ((v.problem a f).base w) Y).obj 1)
    (h : (v.problem a f).Input w g) (u : Subst G K) (t : v.Assignment K)
    (r : ∀ w, G w → K w) (e : ∀ j w y, t j w (r w y) = f j w y)
    (i : Slot a w) : v.Along t ((Subst.rename r).word i.val) (move u (v.lowerPath a f w g)) := by
  apply v.forward_edge f u (Subst.rename r) t i.val _ (v.original_edge a f w g h i)
  intro j
  apply (v.images j).congr
  change (Subst.rename (t j)).nerve.app ((Subst.rename r).nerve.app _) = _
  rw [← Subst.nerve_rename,show (fun x y => t j x (r x y)) = f j from funext fun x =>
    funext fun y => e j x y]

end Values

end Comparison

end
end WeakUnits.Cells.Plane
