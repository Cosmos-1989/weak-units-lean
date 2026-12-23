module
public import WeakUnits.TupleHoms

@[expose] public section

/-! # Top hom truncation expressed entirely by multisimplicial fibres -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
variable {U Z : Pre (product n)}

open Ordinary (RelFun Relative)
open Ordinary Rezk
open Tamsamani.Recursive (Closed homotopyLeg)

open Pasting (Truncated)
open Outer (ob)
open Outer.Action (hom)

open Tuple (Points fibre)

def TopHoms : ∀ {n}, Pre (product n) → Prop
  | 0, U => Truncated (U.obj ())
  | n+1, U => ∀ z : Tuple.Points (C := product n) U 1, TopHoms (n := n) (Tuple.fibre U z)

theorem homs_fold {U : Pre (product (n+1))} (k : Fold (n+1) U)
    (z : Tuple.Points (C := product n) U 1) : Fold n (Tuple.fibre U z) := by
  obtain ⟨a,b,f,w⟩ := Tuple.all_pairs (rho n) (X := extension U) (T := U) (evaluation U)
    k.extend.fibrant.injective k.injective k.counit z
  exact forward (k.extend.hom a b) (Tuple.injective k.injective z) f w

theorem top_comparison (k : CompleteSegal X) (l : InjectiveFibrant U)
    (p : Transform (multi X) U) (w : ∀ t, HEquiv (p.val t)) :
    Top X ↔ TopHoms U := by
  induction n with
  | zero =>
    exact Truncated.iff_of_equiv (object_kan k.fibrant.injective ()) (object_kan l ()) (w ())
  | succ n ih =>
    constructor
    · intro h z
      obtain ⟨a,b,f,v⟩ := Tuple.all_pairs (rho n) p k.fibrant.injective l w z
      exact (ih (k.hom a b) (Tuple.injective l z) f v).mp (Top.homs k h a b)
    intro h
    apply (top_iff k).mpr
    intro a b
    exact (ih (k.hom a b) (Tuple.injective l _) (Tuple.compareHom (rho n) p a b)
      (Tuple.compare_equiv (rho n) p a b k.fibrant.injective l w)).mpr (h _)

theorem truncated_iff (U : Pre (product n)) :
    (truncated n).member U ↔ Fold n U ∧ TopHoms U := by
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨k,(top_comparison k.extend k.injective (evaluation U) k.counit).mp h⟩
  rintro ⟨k,h⟩
  exact ⟨k,k.extend,(top_comparison k.extend k.injective (evaluation U) k.counit).mpr h⟩

theorem target_iff (k : CompleteSegal X) : Top X ↔ TopHoms (model X) :=
  top_comparison k (model_fold k).injective (replace (multi X)) (replace_equiv _)

end Multi
end
end Rect

end Positive
end WeakUnits.Theta
