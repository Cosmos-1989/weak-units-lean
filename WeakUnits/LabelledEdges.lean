module
public import WeakUnits.ConsecutiveChains

@[expose] public section

/-! # Recovering a vertex or arrow from a labelled string of length zero or one -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative)
open Tamsamani Transfer
open Classical
noncomputable section
variable {A : Relative.{1,0}} {I : Type} {U : I → A.Obj} {m k l : Nat}

namespace Labelled

theorem vertex_ext {x y : Labelled A U 0} (h : x.point 0 = y.point 0) : x = y := by
  refine by_edges (funext fun i => ?_) (fun j => Fin.elim0 j)
  have w : i = 0 := by omega
  rw [w,h]

theorem segment_ext {x y : Labelled A U 1} (s : x.point 0 = y.point 0)
    (t : x.point 1 = y.point 1) (e : HEq (x.edge 0) (y.edge 0)) : x = y := by
  refine by_edges (funext fun i => ?_) fun i => ?_
  · rcases two i with rfl|rfl
    · exact s
    · exact t
  have w : i = 0 := by omega
  rw [w]
  exact e

theorem read {x y : Labelled A U 1} (r : x = y) : HEq (x.edge 0) (y.edge 0) := by
  cases r
  rfl

theorem move (x : Labelled A U 1) (s t : I) (l : x.point 0 = s) (r : x.point 1 = t) :
    ∃ f : A.Hom (U s) (U t), HEq f (x.edge 0) := by
  subst s t
  exact ⟨x.edge 0,HEq.rfl⟩

end Labelled

end
end WeakUnits.Rezk.Kan.MG
