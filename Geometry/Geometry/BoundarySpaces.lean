module
public import Geometry.SupportPullbacks
public import Geometry.TruncatedSpaces
public import WeakUnits.StrictNerve

@[expose] public section

/-! # Fixed globe boundaries are simultaneous topological fibres -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site ComponentsOfSpace

namespace Boundary
variable {C : Theta.Cat} {S : Support C} {d : Height S} {z w : C.Obj}
variable (r : Rim d z w) (T : Pre C) (p : ParallelPair S z (T.level 0))

open SupportChart

def fixed : Set (space (T.obj w)) :=
  {x | ∀ e, realize (T.act (r.face e)) x = vertex (T.obj z) (p.side e)}

def sides : Pasting.Sub (T.obj w) :=
  intersect (fun e => Pasting.Arc.fibre (T.act (r.face e)) (p.side e))

theorem range : Set.range (realize (sides r T p).incl) = fixed r T p := by
  unfold sides
  rw [intersection]
  ext x
  rw [Set.mem_iInter]
  exact forall_congr' fun e =>
    Set.ext_iff.mp (fibre_range (T.act (r.face e)) (p.side e)) x

/-- The forward map forgets the two boundary proofs and leaves all
barycentric coordinates unchanged. -/
def compare : space (r.fibre T p) ≃ₜ fixed r T p :=
  identify _ (range r T p)

theorem compare_apply {n : ℕ} (u : (r.fibre T p).obj n) (v : Point n) :
    (compare r T p (atSimplex _ u v)).val = atSimplex (T.obj w) u.val v :=
  atSimplex_map (sides r T p).incl u v

theorem closed : IsClosed (fixed r T p) := by
  rw [← range]
  exact (embedding _).isClosed_range

def labelsOfFibre : ZerothHomotopy (fixed r T p) ≃ₜ labels (r.fibre T p) :=
  (Based.componentIso (compare r T p).symm.toHomotopyEquiv).trans
    (ComponentsOfSpace.homeomorphism _)

theorem labelled_vertex (u : (r.fibre T p).obj 0) :
    labelsOfFibre r T p (.mk (compare r T p (vertex _ u))) = (r.fibre T p).cls u := by
  change label _ ((compare r T p).symm (compare r T p _)) = _
  rw [Homeomorph.symm_apply_apply,at_vertex]

theorem fixed_vanishing (h : r.ZeroFibres T) (N : Type*) [Fintype N] [Nonempty N]
    (x : fixed r T p) : Subsingleton (HomotopyGroup N (fixed r T p) x) := by
  let E := (compare r T p).symm.toHomotopyEquiv
  have := vanishing (h p) N (E.toFun x)
  exact ⟨fun _ _ => (Based.bijective N E x).injective (Subsingleton.elim _ _)⟩

end Boundary

end
end WeakUnits.Geometry
