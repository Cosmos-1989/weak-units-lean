module
public import WeakUnits.DetectRectangles
public import WeakUnits.RowFunctorial

@[expose] public section

/-! # Complete Segal objects on a single exterior simplicial direction -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

open Boundary (under closed good tests)
open Outer (CompleteSegal)
open Pasting (Sub PartialMap)
variable {Y Z : Pre (delta (theta n))}

open Row (fibrantModel fibrantMap replace replace_equiv replace_fibrant replace_iff)
variable {X T : Pre (theta (n+1))}

/-- A complete Segal direction with homotopically constant object row
and complete inner rows. -/
structure Layer (Y : Pre (delta (theta n))) : Prop extends Regular Y where
  axis : AxisComplete Y
  each : ∀ i, CompleteSegal (rowAt (rows Y) i)

theorem Layer.complete (h : Layer Y) : CompleteSegal (n := n+1) (recover Y) :=
  h.toRegular.complete (h.each 1) h.axis

theorem layer_of_sample (p : Transform (sample X) Y) (k : CompleteSegal X)
    (l : InjectiveFibrant Y) (w : ∀ t, HEquiv (p.val t)) : Layer Y := by
  have v := regular (S := Support.thetaSystem n) p w k.fibrant l
  refine ⟨v,(axis_transport p w).mp ((axis_iff (W := site n) (S := Support.thetaSystem n)
    (good k.fibrant (site (n+1)))).mpr k.complete.first),?_⟩
  intro i
  let e := rowMap (arrow (lattice (theta n)) p) i
  let u : Transform (Row.slice X i) (rowAt (rows Y) i) := e
  have r : InjectiveFibrant (rowAt (rows Y) i) := row_injective v.fibrant i
  have q := Row.complete_reflect
    (replace_fibrant (X := Row.slice X i) (fun _ => object_kan k.fibrant.injective _))
    (Row.complete k i |> fun h => Row.complete_transfer h
      (replace_fibrant (fun _ => object_kan h.fibrant.injective _)) (replace _) (replace_equiv _))
    (fibrantMap (Row.toModel k i))
    (fun t => (replace_iff _ t).mpr (Row.equivalent k i t))
  exact Row.complete_reflect r (Row.complete_transfer q
    (replace_fibrant (fun _ => object_kan r _)) (fibrantMap u)
    (fun t => (replace_iff _ t).mpr (w (i,t)))) (replace _) (replace_equiv _)

theorem layer_iff (Y : Pre (delta (theta n))) :
    Layer Y ↔ Regular Y ∧ AxisComplete Y ∧ CompleteSegal (bead Y) := by
  refine ⟨fun l => ⟨l.toRegular,l.axis,l.each 1⟩,?_⟩
  rintro ⟨k,h,d⟩
  exact layer_of_sample (εfull Y) (k.complete d h) k.injective k.counit

abbrev sampleModel (X : Pre (theta (n+1))) := fibrantModel (sample X)

theorem layer (k : CompleteSegal X) : Layer (sampleModel X) :=
  layer_of_sample (replace _) k (replace_fibrant (X := sample X) (fun _ => object_kan k.fibrant.injective _))
    (replace_equiv _)

abbrev unit (X : Pre (theta (n+1))) : Transform X (recover (sampleModel X)) :=
  transpose (replace (sample X))

theorem unit_equiv (k : CompleteSegal X) (t) : HEquiv ((unit X).val t) :=
  transpose_equiv (S := Support.thetaSystem n) (replace (sample X)) k.fibrant
    (layer k).complete.fibrant (layer k).toRegular (replace_equiv _) t


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
