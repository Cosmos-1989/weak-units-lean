module
public import Geometry.GridFibreEquivalence
public import Geometry.SquareIsomorphisms

@[expose] public section

/-! # Matching the actual maps of all iterated hom fibres after geometric realization -/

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

variable (t : (product m).Obj)

abbrev onGlobe := (s.descend u).square.left.val ((rho m).obj t)

abbrev onBox := (s.descend u).square.right.val t

theorem naturality :
    Commutes (realize (onGlobe s u t)).hom (realize (onBox s u t)).hom
      (realize (comparison p u t)).hom
      (realize (comparison q (s.descend u).bound t)).hom := by
  apply of_square
  exact Pasting.Map.ext fun x => ((s.descend u).square.component t x).symm

theorem detects :
    Detects (realize (onGlobe s u t)).hom (realize (onBox s u t)).hom
      (realize (comparison p u t)).hom :=
  (naturality s u t).detects (equivalence p u t).2.2.1
    (equivalence q (s.descend u).bound t).2.2.1

theorem preserves (w : Realization.Pointwise s.left) :
    (RealizedEquivalence (onGlobe s u t) ∧ weakHomotopy (realize (onGlobe s u t)).hom) ∧
    (RealizedEquivalence (onBox s u t) ∧ weakHomotopy (realize (onBox s u t)).hom) :=
  ⟨all_groups ((s.preserves_at u w).1 _),all_groups ((s.preserves_at u w).2 _)⟩

theorem ambient_grid :
    Commutes (realize (onBox s u t)).hom
      (realize ((s.right.val ((p.restrict u).boxes.shape t)).thenMap
        (changeIndex V (s.gridIndex u t)))).hom
      (realize ((p.restrict u).boxes.incl t)).hom
      (realize ((q.restrict (s.descend u).bound).boxes.incl t)).hom :=
  of_square (s.inherited_right u t).symm

end
end WeakUnits.Geometry.GridBoundary
