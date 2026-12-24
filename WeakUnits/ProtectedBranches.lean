module
public import WeakUnits.SpliceRoutes

@[expose] public section

/-! # The extreme branches of a longest route are minimal and maximal in the entire diagram -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k q r : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

theorem depth_cons (D : Widths U) (a : Sigma G) (l : List (Sigma G)) :
    depth D (a :: l) = (branches D G).onGen a.2 + depth D l := tally_cons _ _ _

namespace Extremes
variable (e : Extremes D l) (s : Simple x) (p : Longest D x l)
include s p

theorem minimal (h : Path D x (m ++ e.initial :: n)) : depth D m = 0 := by
  have b := p.max (Path.splice_at s h (e.path p.path))
  have f : depth D l =
      depth D e.pre + depth D (e.initial :: (e.mid ++ e.final :: e.post)) := by
    apply (congrArg (depth D) e.eqn).trans
    rw [depth_append,List.append_assoc,List.singleton_append]
  rw [f,e.before,depth_append] at b
  omega

theorem maximal (h : Path D x (m ++ e.final :: n)) : depth D n = 0 := by
  have b := p.max (Path.splice_at s (e.ending p.path) h)
  have f : depth D l = depth D ((e.pre ++ e.initial :: e.mid) ++ e.final :: e.post) := by
    apply (congrArg (depth D) e.eqn).trans
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [f,depth_append,depth_append D (e.pre ++ e.initial :: e.mid) (e.final :: e.post),
    depth_cons,depth_cons _ _ e.post,e.after] at b
  omega

theorem input_unary (h : Earlier D x α e.initial) : unary D (Tile.symbol α.2) := by
  obtain ⟨a,b,c,k⟩ := h
  have r : Path D x ((a ++ α :: b) ++ e.initial :: c) :=
    by rw [List.append_assoc,List.cons_append]; exact k
  have t := e.minimal s p r
  rw [depth_append,depth_cons] at t
  apply (no_branch D _).mp
  rw [number,Weight.single]
  omega

theorem output_unary (h : Earlier D x e.final α) : unary D (Tile.symbol α.2) := by
  obtain ⟨a,b,c,k⟩ := h
  have t := e.maximal s p k
  rw [depth_append,depth_cons] at t
  apply (no_branch D _).mp
  rw [number,Weight.single]
  omega

theorem arm_unary (h : Shield.Arm D x e.initial e.final α) : unary D (Tile.symbol α.2) :=
  h.elim (e.input_unary s p) (e.output_unary s p)

theorem different : e.initial ≠ e.final := by
  have t := e.ordered p.path
  intro k
  exact Earlier.irrefl s _ ((congrArg (Earlier D x e.initial) k.symm).mp t)

end Extremes

end Paths

end
end WeakUnits.Cells.Plane
