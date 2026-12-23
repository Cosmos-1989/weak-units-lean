module
public import WeakUnits.RowStraighteningEquiv

@[expose] public section

/-! # The Segal test is preserved by straightening a homotopy constant zero row -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Fixed

open Unital.Ordinal (atVertex)
variable {R Q : Space (lattice C)}

variable (k : Fibrant R)
include k

theorem vread_kan (t : C.Obj) (i : Fin (a+1)) : KanFibration (vread R t i) :=
  Bar.Diagram.NatMap.kan_seq (vertices_kan k a t) (projection i (Probes.object_kan k _))

theorem graph_equiv (h : Globular R) (a : Nat) (t : C.Obj) :
    HEquiv (between (forget R) a t).map :=
  (between (forget R) a t).equiv (kan_rows k _) (Probes.object_kan k _)
    (fun _ => read_kan k t (0 : Fin 2)) (fun _ => vread_kan k t (0 : Fin 2))
    (forget_weak k h _) (fun _ => forget_weak k h _)

theorem segal (h : Globular R) (g : Segal R) : Segal (obj R) := by
  intro a t
  apply HEquiv.cancel_right (graph_equiv k h a t)
  rw [compare_read]
  exact (forget_weak k h _).comp (g a t)

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
