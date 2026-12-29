module
public import Geometry.TupleDiscreteAction

@[expose] public section

/-! # Derived fibres and the strict Tamsamani formulas with all outer operators -/
namespace WeakUnits.Geometry.Sites.InnerTuples.Discretization
open CategoryTheory
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (send)
open Tamsamani Tamsamani.Transfer Tamsamani.Coordinates
open Tamsamani.Fibres (Link)
noncomputable section
variable {m n r k : ℕ} {U V : Full (grid (n+1))}
    {A B : Tamsamani.Space.{0} (n+1)}
    {l : Link (read U) A}
    (d : Tamsamani.Delta r m) (a : Tamsamani.Tuple l.row m)

theorem all_operators :
    Nonempty (Tamsamani.Fibres.Arrow (l.cut a) (l.cut (a ∘ d.app))
      (Sites.readMap (Index.onFibre (restrictIndex d a)))
      (fibreMap A (l.list a) d)) ∧
    Index.onFibre (restrictIndex d a) ≫ Index.component _ =
      Index.component _ ≫ Index.onDerived (restrictIndex d a) :=
  ⟨⟨action d a⟩, natural d a⟩

variable {f : U ⟶ V} {g : Tamsamani.Hom A B} {b : Link (read V) B}
    (s : Tamsamani.Fibres.Arrow l b (Sites.readMap f) g)

theorem all_maps :
    Nonempty (Tamsamani.Fibres.Arrow (l.cut a) (b.cut (next s a))
      (Sites.readMap (Index.onFibre (Index.along f (points s a)))) (over g (sets s a))) ∧
    Index.onFibre (Index.along f (points s a)) ≫ Index.component _ =
      Index.component _ ≫ Index.onDerived (Index.along f (points s a)) ∧
    (Sites.Fibrant U → Sites.Fibrant V → pointwise _ f →
      pointwise _ (Index.onFibre (Index.along f (points s a))) ∧
      pointwise _ (Index.onDerived (Index.along f (points s a)))) :=
  ⟨⟨cut s a⟩,Index.natural _,Index.weak_along _ _⟩

theorem all_tuples (h : iterated (n+1) U)
    (z : Theta.Positive.Rect.Tuple.Points (C := grid n) (read U) m) (l : Link (read U) A) :
    ∃ t : Tamsamani.Tuple l.row m, l.chart.list t = z ∧
      TupleComparison U (l.chart.list t) ∧
      Nonempty (Link (read (InnerTuples.fibre U (l.chart.list t)))
        (Tamsamani.fibre A (l.list t))) := by
  obtain ⟨t,e⟩ := l.grid_onto z
  exact ⟨t,e,tuple_comparison U _ h,⟨l.cut t⟩⟩

end
end WeakUnits.Geometry.Sites.InnerTuples.Discretization
