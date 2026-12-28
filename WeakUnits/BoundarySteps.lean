module
public import WeakUnits.BoundaryComparison

@[expose] public section

/-! # Both directions of the rectangle comparison on specified parallel pairs -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)
namespace Fibres
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Multi (Fold)
open Pasting (Simp Map)
variable {n m k : Nat}
  {X : Pre (theta n)} {U : Pre (product n)}
namespace Bridge
variable {Y : Pre (theta (m+1))} {V : Pre (product (m+1))} (p : Bridge Y V)
  (a b : (ob (C := theta m) Y).obj 0)

abbrev pair : Rect.Direct.Pair (C := product m) V :=
  Tuple.names (rho m) p.map a b

def step : Bridge (hom (C := theta m) Y a b)
    (Rect.Direct.hom (C := product m) V (p.pair a b)) where
  map := Tuple.compareHom (rho m) p.map a b
  complete := p.complete.hom a b
  folded := Multi.homs_fold p.folded _
  equiv := Tuple.compare_equiv (rho m) p.map a b p.complete.fibrant.injective
    p.folded.injective p.equiv

/-- The comparison on this hom object is the restriction of the old
map at the corresponding suspended shape, in every simplicial degree. -/
theorem restrict_step (t : (product m).Obj)
    (v : ((multi (hom (C := theta m) Y a b)).obj t).obj k) :
    (((p.step a b).map.val t).app v).val = (p.map.val (1,t)).app v.val := rfl

/-- Starting from a pair in the grid, match its components in the
preceding fibre and transport the comparison to this very pair. -/
theorem reverse_step (z : Rect.Direct.Pair (C := product m) V) :
    ∃ a b, ∃ r : Bridge (hom (C := theta m) Y a b) (Rect.Direct.hom V z),
      (∀ j, (V.obj (0,(product m).pt)).cls (p.pair a b j) =
        (V.obj (0,(product m).pt)).cls (z j)) ∧
      ∃ f : Transform (Rect.Direct.hom V (p.pair a b)) (Rect.Direct.hom V z),
        (∀ t, HEquiv (f.val t)) ∧ r.map = (p.step a b).map.thenMap f := by
  obtain ⟨x,h⟩ := (Tuple.object_equiv (rho m) p.map p.equiv (product m).pt).onto (z 0)
  obtain ⟨y,g⟩ := (Tuple.object_equiv (rho m) p.map p.equiv (product m).pt).onto (z 1)
  have c : ∀ j, (V.obj (0,(product m).pt)).cls (p.pair x y j) =
      (V.obj (0,(product m).pt)).cls (z j) :=
    Unital.Extension.Pin.pair_cases h g
  obtain ⟨f,w⟩ := Tuple.shift p.folded.injective (s := p.pair x y) (t := z) c
  let d := p.step x y
  exact ⟨x,y,⟨d.map.thenMap f,d.complete,Multi.homs_fold p.folded z,
    fun t => (d.equiv t).comp (w t)⟩,c,f,w,rfl⟩

end Bridge
end Fibres
end Grid
end
end WeakUnits.Theta.Direct
