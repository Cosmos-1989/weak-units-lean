module
public import WeakUnits.StripCoordinates

@[expose] public section

/-! # Active arrows of vertical strings are determined by the two strings -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


variable {G : U.Ends → Type} {X : (theta 1).Obj}

variable {P Q R : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

open Interval
abbrev CollapseTo {P Q : Profile 1} (s : Strip G P.shape) (t : Strip G Q.shape)
    (f : Pasting.Arrow P.outer.len Q.outer.len) (h : Increasing f) :=
  coarsen (P := Q) (X := P.shape) f h t = s

structure Refines (P Q : Profile 1) (s : Strip G P.shape) (t : Strip G Q.shape) where
  arrow : Pasting.Arrow P.outer.len Q.outer.len
  positive : Increasing arrow
  active : Support.Ordinal.Active arrow
  value : CollapseTo (P := P) (Q := Q) s t arrow positive

namespace Refines

theorem blocks (f : Refines P Q s t) (p : l < u) (w : u ≤ P.outer.len) :
    portion s p w =
      portion t (f.positive _ _ (Nat.le_trans (Nat.le_of_lt p) w) w p) (f.arrow.bound _ w) :=
  (congrArg (fun x : Strip G P.shape => portion x p w) f.value.symm).trans
    (read_coarsen (P := Q) (Q := P) f.arrow f.positive t p w)

theorem coordinate (f : Refines P Q s t) (l) (w : l ≤ P.outer.len) :
    level s l w = level t _ (f.arrow.bound l w) := by
  have z : level t _ (f.arrow.bound 0 (Nat.zero_le _)) = 0 := by
    have v (j : Nat) (w : j ≤ Q.outer.len) (k : j = 0) : level t j w = 0 := by
      subst j; rfl
    exact v _ _ f.active.1
  rcases Nat.eq_zero_or_pos l with rfl|p
  · exact z.symm
  have e := rise t (f.positive _ _ (Nat.zero_le _) w p) (f.arrow.bound _ w)
  refine Eq.trans ?_ e.symm
  rw [z,Nat.zero_add,← f.blocks p w]
  exact dite_eq_left p

theorem unique (f g : Refines P Q s t) : f = g := by
  have e : f.arrow = g.arrow := Pasting.Arrow.ext (fun i w =>
    level_injective t ((f.coordinate i w).symm.trans (g.coordinate i w)))
  cases f; cases g; cases e; rfl

theorem from_blocks (f : Pasting.Arrow P.outer.len Q.outer.len) (h : Increasing f)
    (a : Support.Ordinal.Active f) (v : ∀ i : Fin P.outer.len, boxes s i =
      portion t (h.step i) (f.bound _ i.isLt)) :
    Nonempty (Refines P Q s t) := by
  refine ⟨⟨f,h,a,Band.ext P.positive ?_⟩⟩
  intro i
  exact (portion_one _ i.isLt).symm.trans ((read_coarsen (P := Q) (Q := P) f h t
    (Nat.lt_succ_self i.val) i.isLt).trans (v i).symm)

end Refines

end Band

end
end WeakUnits.Cells.Plane
