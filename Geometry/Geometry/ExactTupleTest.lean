module
public import Geometry.TopCellReduction

@[expose] public section

/-! # Equivalence tests for the given map in all three models at the top -/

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

open RecognitionTest.LabelMap (weakHomotopy)
variable {j : Bridge K S} {k : Bridge L T} {l : Link S A} {r : Link T B}
  {g : Tamsamani.Hom A B} (s : Square j k)

structure Original {M N : Pasting.Simp} (v : Pasting.Map M N)
    (i : ZerothHomotopy (space M) ≃ₜ cells A) (j : ZerothHomotopy (space N) ≃ₜ cells B)
    (g : Tamsamani.Hom A B) : Prop where
  natural : ∀ x, project j (realize v x) = g.app (project i x)
  equivalence : RealizedEquivalence v ↔ Function.Bijective (g.app (p := ()) (k := 0))
  weak : weakHomotopy (realize v).hom ↔ Function.Bijective (g.app (p := ()) (k := 0))

structure Exact (s : Square j k) (l : Link S A) (r : Link T B) (g : Tamsamani.Hom A B) : Prop where
  source : Reduction (on_theta j l) (label j l) ∧ Reduction (on_grid l) l.cell
  target : Reduction (on_theta k r) (label k r) ∧ Reduction (on_grid r) r.cell
  theta : Original (s.left.val ()) (on_theta j l) (on_theta k r) g
  grid : Original (s.right.val ()) (on_grid l) (on_grid r) g
  discrete : DK g ↔ Function.Bijective (g.app (p := ()) (k := 0))

theorem exact_top (d : Arrow l r s.right g) (u : Multi.TopHoms S) (v : Multi.TopHoms T) :
    Exact s l r g := by
  have a := both j l u
  have b := both k r v
  have c := on_zero (s.left.val ()) (on_theta j l) (on_theta k r) g (theta_natural s d)
    (truncated j u) (truncated k v)
  have h := on_zero (s.right.val ()) (on_grid l) (on_grid r) g (natural d) u v
  refine ⟨⟨a.1,a.2.1⟩,⟨b.1,b.2.1⟩,⟨fun x => theta_natural s d (.mk x),c.2.1,c.2.2⟩,
    ⟨fun x => natural d (.mk x),h.2.1,h.2.2⟩,?_⟩
  exact (d.detects j.folded k.folded u v).trans
    ⟨fun w => h.1.mp (w ()),fun z _ => h.1.mpr z⟩

end
end WeakUnits.Geometry.DiscreteBoundary
