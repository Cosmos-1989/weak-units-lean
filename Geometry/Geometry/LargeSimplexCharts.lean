module
public import Geometry.LargeTransfer
public import Geometry.Coordinates

@[expose] public section

/-! # Simplex charts for geometric realization in the universe of the relative nerve -/
namespace WeakUnits.Geometry.Large
open CategoryTheory Opposite Tamsamani Convexity
open scoped Simplicial
noncomputable section
namespace Charts
variable {m n : ℕ} {X Y : Space.{1} 0} {B : TopCat.{1}}

def chart (X : Space.{1} 0) (s : X.pt () n) : C(Point n,space X) :=
  (space X).toSSetObjEquiv (op ⦋n⦌) ((universal X).app (p := ()) (k := n) s)

def vertex (X : Space.{1} 0) (s : X.pt () 0) := chart X s (StdSimplex.single 0)

theorem naturality (f : Tamsamani.Hom X Y) (s : X.pt () n) (p : Point n) :
    realize f (chart X s p) = chart Y (f.app s) p :=
  congrArg (fun g => (space Y).toSSetObjEquiv (op ⦋n⦌)
    (Tamsamani.Hom.app (n := 0) (p := ()) (k := n) g s) p) (natural f)

theorem restriction (a : Delta m n) (s : X.pt () n) (p : Point m) :
    chart X (X.res () a s) p = chart X s (StdSimplex.map (simplex a) p) :=
  congrArg (fun t => (space X).toSSetObjEquiv (op ⦋m⦌) t p)
    ((universal X).nat (p := ()) (q := ()) () a s)

theorem chart_adj (a : Tamsamani.Hom X (singular B)) (s : X.pt () n) (p : Point n) :
    adj X B a (chart X s p) = B.toSSetObjEquiv (op ⦋n⦌) (a.app s) p := by
  have e : (universal X).comp (back (TopCat.toSSet.map (adj X B a))) = a := by
    apply (adj _ _).injective
    rw [adj_post,universal_eq,Category.id_comp]
  exact congrArg (fun g => B.toSSetObjEquiv (op ⦋n⦌)
    (Tamsamani.Hom.app (n := 0) (p := ()) (k := n) g s) p) e

end Charts
end
end WeakUnits.Geometry.Large
