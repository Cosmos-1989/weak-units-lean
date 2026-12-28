module
public import Geometry.DetectOnZeroTypes

@[expose] public section

/-! # Stationary reductions and comparison over the same discrete set -/

namespace WeakUnits.Geometry.DiscreteBoundary
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Direct.Grid.Fibres
open Tamsamani.Fibres
open Tamsamani.Recursive.Essential (Obj DK)
open ComponentsOfSpace (homeomorphism at_vertex)
variable {n m : ℕ} {P Q : Pre (theta n)} {U V : Pre (product n)}
  {X Y : Tamsamani.Space.{0} n}
  {S T : Pre (product 0)} {A B : Tamsamani.Space.{0} 0}
  {K L : Pre (theta 0)}

structure Reduction {M : Pasting.Simp} (e : ZerothHomotopy (space M) ≃ₜ cells A)
    (name : M.obj 0 → Obj A) : Prop where
  on_vertices : ∀ x, project e (vertex _ x) = name x
  universal : Fibrewise.Universal (project e)
  fixed : ∀ v : Obj A → M.obj 0, (∀ i, name (v i) = i) →
    ∃ s : Fibrewise.Splitting (project e), ∀ i, s.sectionMap i = vertex M (v i)

theorem reduction {M : Pasting.Simp} (k : Pasting.Truncated M)
    {e : ZerothHomotopy (space M) ≃ₜ cells A} {name : M.obj 0 → Obj A}
    (h : ∀ x, e (.mk (vertex _ x)) = name x) : Reduction e name :=
  ⟨h,(full_reduction e k).1,fun v w =>
    (full_reduction e k).2 v (fun i => (h (v i)).trans (w i))⟩

theorem truncated (j : Bridge K S) (k : Multi.TopHoms S) : Pasting.Truncated (K.obj ()) :=
  Pasting.Truncated.pull (object_kan j.complete.fibrant.injective ()) (j.equiv ()) k

theorem both (j : Bridge K S) (l : Link S A) (k : Multi.TopHoms S) :
    Reduction (on_theta j l) (label j l) ∧ Reduction (on_grid l) l.cell ∧
    ∀ x, project (on_grid l) (realize (j.map.val ()) x) = project (on_theta j l) x :=
  ⟨reduction (truncated j k) (labelled j l),reduction k (vertex_cell l),fun _ => rfl⟩

theorem over_boxes (p : Link U X) (k : Multi.Fold n U) (t : Multi.TopHoms U)
    (b : Boxes U 0 S) :
    ∃ Z, ∃ h : Homs X 0 Z, ∃ l : Link S Z,
      Matches p b h l ∧ Reduction (on_grid l) l.cell := by
  obtain ⟨Z,h,l,v⟩ := p.at_grid b
  exact ⟨Z,h,l,v,reduction (Tamsamani.Fibres.on_grid b k t).2 (vertex_cell l)⟩

theorem over_homs (p : Link U X) (k : Multi.Fold n U) (t : Multi.TopHoms U)
    (h : Homs X 0 A) :
    ∃ S, ∃ b : Boxes U 0 S, ∃ l : Link S A,
      Matches p b h l ∧ Reduction (on_grid l) l.cell := by
  obtain ⟨S,b,l,v⟩ := p.at_hom h
  exact ⟨S,b,l,v,reduction (Tamsamani.Fibres.on_grid b k t).2 (vertex_cell l)⟩

end
end WeakUnits.Geometry.DiscreteBoundary
