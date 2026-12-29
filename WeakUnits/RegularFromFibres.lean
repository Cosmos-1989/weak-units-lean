module
public import WeakUnits.FibreOfComposables
public import WeakUnits.RelativeSplitRows
public import WeakUnits.TransferOuterTests

@[expose] public section

/-! # Passing globularity and all spine maps from a family to an injectively fibrant representative -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)
namespace Outer
open Prolong (graph read Segal)
open Prolong.Full (rows)
open Pasting (StringDiagram)
variable {T U : Pre (delta C)} (p : Family T S)

open Prolong (lattice between compare_read)
open Prolong.Full (Regular forms)
variable (k : KanObject S) (u : Transform T U) (w : Theory.Pointwise u)
  (l : InjectiveFibrant U)

include p k w l in
theorem spines_iff : Segal (rows U) ↔ ∀ s, Segal (rows (p.fibre s)) := by
  apply Iff.trans _ (segal_iff p k)
  let v := arrow (lattice C) u
  have a : Fibrant (rows U) := (forms C).restrict_fibrant l
  have e (n : Nat) (x : C.Obj) : HEquiv (between v n x).map :=
    (between v n x).equiv (p.total_kan k (0,x)) (Site.object_kan l (0,x))
      (fun _ => vertex_kan p x (0 : Fin 2))
      (fun _ => Prolong.Fixed.vread_kan a x (0 : Fin 2)) (w _) (fun _ => w _)
  constructor
  · intro g n x
    exact HEquiv.cancel_right (e n x)
      ((congrArg HEquiv (compare_read v n x)).mpr ((w _).comp (g n x)))
  intro g n x
  exact HEquiv.cancel_left (w (n,x))
    ((congrArg HEquiv (compare_read v n x)).mp ((g n x).comp (e n x)))

include p k w l in
theorem regular (h : ∀ s, Regular (p.fibre s)) : Regular U :=
  ⟨l,(globular_iff u w).mp (globular p k (fun s => (h s).zero)),
    (spines_iff p k u w l).mpr (fun s => (h s).spines)⟩

end Outer
end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
