module
public import WeakUnits.SkeletonBoundaryTests
public import WeakUnits.TruncatedLayers

@[expose] public section

/-! # Parallel top cells and the lifting test in all dimensions -/

namespace WeakUnits.Theta
open Site
open Pasting (Simp SimpIso KanFibration TrivialFibration Truncated HEquiv)
open Pasting.Skeleta (Higher higher_iso zero_fibres)
open Positive Entire SmallObject
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {X Y T : Pre C} {n r : Nat}
noncomputable section

namespace TopTests

open Positive.Rect.Multi (Top)
open Pasting.Arc (fibre)
open Collapse (topGlobe)

theorem parallel (a : Rim d z w) (k : InjectiveFibrant X) :
    Higher 2 ((d.unit X).val w) ↔ a.ZeroFibres X := by
  rw [fibres k]
  constructor
  · intro h p
    exact (a.iso p).truncated (h (a.bound p))
  intro h b
  rw [← a.bound_pair b]
  exact (a.iso (a.pair b)).symm.truncated (h (a.pair b))

section
variable (X : Pre (theta 0))

def emptyLabel : (((height 0).right X).obj ()).obj 0 :=
  ⟨fun _ h => False.elim h,fun _ _ h => False.elim h⟩

def absolute (b : (((height 0).right X).obj ()).obj 0) :
    SimpIso (fibre (((height 0).unit X).val ()) b).toSimp (X.obj ()) where
  to := (fibre (((height 0).unit X).val ()) b).incl
  inv := ⟨fun t => ⟨t,Label.ext fun _ h => False.elim h⟩,fun _ _ => Subtype.ext rfl⟩
  left _ := Subtype.ext rfl
  right _ := rfl

theorem ground (k : InjectiveFibrant X) :
    Higher 2 (((height 0).unit X).val ()) ↔ Truncated (X.obj ()) :=
  (fibres k).trans ⟨fun h => (absolute X (emptyLabel X)).symm.truncated (h _),
    fun h b => (absolute X b).truncated h⟩
end

variable {X : Pre (theta n)}

theorem top_iff (k : InjectiveFibrant X) :
    Higher 2 (((height n).unit X).val (topGlobe n).obj) ↔ Top X := by
  cases n with
  | zero => exact ground X k
  | succ n => exact parallel (topRim n) k

def generator (n : Nat) := test 2 (height n) (topGlobe n).obj

theorem top_valid (k : InjectiveFibrant X) (t : Top X) (m : Nat) :
    TrivialFibration ((generator n m).inc.into X) := valid ((top_iff k).mpr t) m

theorem top_criterion (k : InjectiveFibrant X) (l : ∀ m, Extends (generator n m).inc X) :
    Top X := (top_iff k).mp (criterion l)

end TopTests
end
end WeakUnits.Theta
