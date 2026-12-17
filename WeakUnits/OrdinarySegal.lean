module
public import WeakUnits.StrictNerve
public import WeakUnits.OrdinalNerve

@[expose] public section

/-! # Ordinary categories and the globe test on Θ₁ -/
namespace WeakUnits.Interval
open Theta Theta.Site Theta.Strings
variable {D : Type} {A : Category D} {X : OrdinalShape}

namespace Ordinary
def node (p : Chain A 0) := p.vertex 0 (Nat.zero_le _)
def line (p : Chain A 1) := p.edge 0

theorem node_one : Function.Injective (node (A := A)) :=
  fun p q h => Chain.eq_edge (fun j => Fin.elim0 j)
    (p.total_src.trans (h.trans q.total_src.symm))

theorem line_one : Function.Injective (line (A := A)) := by
  intro p q h
  apply Chain.eq_edge
  · intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact h
  exact congrArg A.src h

noncomputable def spokes (p : Strip (C := base) (ordinary A) X) : Chain.Spokes A X.len where
  obj i hi := node (p.obj i hi)
  arr i := line (p.col i)
  src i := ((p.col i : Chain A 1).edge_src (0 : Fin 1)).trans (congrArg (node (A := A)) (p.left i))
  dst i := ((p.col i : Chain A 1).edge_dst (0 : Fin 1)).trans (congrArg (node (A := A)) (p.right i))

theorem reconstruct (p : Strip (C := base) (ordinary A) X) :
    Strip.read (C := base) (ordinary A) (X := X) (spokes p).build = p :=
  Strip.ext (fun i hi => node_one ((spokes p).build_vertex i hi))
    (fun j => line_one ((spokes p).build_edge j))

theorem unique (p q : Chain A X.len)
    (h : Strip.read (C := base) (ordinary A) (X := X) p = Strip.read (ordinary A) (X := X) q) :
    p = q :=
  Chain.eq_edge (fun j => congrArg (fun w : Strip (C := base) (ordinary A) X => line (A := A) (Strip.col w j)) h)
    (p.total_src.trans ((congrArg (fun w : Strip (C := base) (ordinary A) X => node (A := A) (Strip.obj w 0 (Nat.zero_le _))) h).trans
      q.total_src.symm))

theorem spine (A : Category D) : Spine (C := base) (ordinary A) :=
  fun _ p => ⟨_,reconstruct p,fun _ e => unique _ _ (e.trans (reconstruct p).symm)⟩

end Ordinary

theorem ordinary_strict (A : Category D) : StrictSegal (Support.thetaSystem 1) (ordinary A) :=
  from_spine (theta_constant 0) (Ordinary.spine A) (PresentationByCategory.zero _).strict

end WeakUnits.Interval
