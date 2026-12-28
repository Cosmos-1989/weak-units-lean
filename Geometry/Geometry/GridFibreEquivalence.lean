module
public import Geometry.GroupSquares

@[expose] public section

/-! # The realized comparison restricts to the specified closed subspaces -/

namespace WeakUnits.Geometry.GridBoundary
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Direct.Grid Theta.Direct.Grid.Fibres
open RecognitionTest.LabelMap (weakHomotopy weak_of_equivalence)
variable {n m k : ℕ} {X Y : Pre (theta n)} {U V : Pre (product n)}
variable {p : Bridge X U} {q : Bridge Y V} (s : Square p q)
  {A : Pre (theta m)} (u : Globes X m A)

variable {K L M N : Pasting.Simp}

theorem of_square {f : Pasting.Map K L} {g : Pasting.Map M N}
    {a : Pasting.Map K M} {b : Pasting.Map L N}
    (h : f.thenMap b = a.thenMap g) :
    Commutes (realize f).hom (realize g).hom (realize a).hom (realize b).hom := by
  apply commutes
  have e : realize f ≫ realize b = realize a ≫ realize g := by
    rw [← realize_comp,← realize_comp,h]
  exact fun x => congrArg (fun t => t x) e

variable (p) (t : (product m).Obj)

abbrev comparison := (p.restrict u).map.map.val t

abbrev ambient := (p.map.val (u.shape t)).thenMap
  (changeIndex U ((p.restrict u).index t))

theorem on_subspace :
    Commutes (realize (comparison p u t)).hom (realize (ambient p u t)).hom
      (realize (u.incl t)).hom (realize ((p.restrict u).boxes.incl t)).hom :=
  of_square ((p.restrict u).square t).symm

theorem equivalence :
    Topology.IsClosedEmbedding (realize (u.incl t)) ∧
    Topology.IsClosedEmbedding (realize ((p.restrict u).boxes.incl t)) ∧
    RealizedEquivalence (comparison p u t) ∧
    weakHomotopy (realize (comparison p u t)).hom :=
  ⟨globe_closed u t,box_closed _ _,all_groups ((p.restrict u).map.equiv t)⟩

include p in
theorem from_grid {B : Pre (product m)} (v : Boxes U m B) :
    ∃ A : Pre (theta m), Nonempty (Globes X m A) ∧
      ∃ r : Bridge A B, ∀ x, RealizedEquivalence (r.map.val x) ∧
        weakHomotopy (realize (r.map.val x)).hom := by
  obtain ⟨A,h,⟨r⟩⟩ := p.lift v
  exact ⟨A,h,r,fun x => all_groups (r.equiv x)⟩

end
end WeakUnits.Geometry.GridBoundary
