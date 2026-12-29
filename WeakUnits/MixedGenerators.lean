module
public import WeakUnits.MixedGlobularTests

@[expose] public section

/-! # Presenting each of the intermediate complete Segal model structures by a small family -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}

open SmallObject Entire
open Pasting (TrivialFibration)
namespace Presentation

inductive TestIndex (A : Cat) (I J : Type)
  | row (m : Nat) (i : I)
  | globular (a : A.Obj) (m : Nat)
  | spine (a : A.Obj) (l m : Nat)
  | outer (i : J)

variable (R : Theory (CSS n r)) (L : Theory (CSS (n+1) r))

def test : TestIndex (shape n r) R.Key L.Key → Test (shape n (r+1))
  | .row m i => Rows.freeTest m (R.test i)
  | .globular t m => testZero t m
  | .spine t l m => Tests.Spine.test l t m
  | .outer i => (diagonal n r).pullTest (L.test i)

variable {Y : Pre (shape n (r+1))}

theorem valid (h : CSS n (r+1) Y) (i : TestIndex (shape n r) R.Key L.Key) :
    TrivialFibration ((test R L i).inc.into Y) := by
  cases i with
  | row b j => exact Rows.free_valid (R.test j) b (R.valid (h.row b) j)
  | globular t m => exact validZero h.fibrant h.1.zero t m
  | spine t l m => exact Tests.Spine.valid h.fibrant h.1.spines l t m
  | outer j => exact (diagonal n r).test_valid _ (L.valid (right h) j)

theorem criterion (k : InjectiveFibrant Y) (e : ∀ i, Extends (test R L i).inc Y) :
    CSS n (r+1) Y := by
  have g : Regular (C := shape n r) Y :=
    ⟨k,detectsZero k (fun t m => e (.globular t m)),
      Tests.Spine.criterion k (fun a t m => e (.spine t a m))⟩
  refine of_extension ⟨g,?_⟩ (L.criterion ((diagonal n r).right_fibrant k) ?_)
  · exact fun a => R.criterion (row_injective g.fibrant a)
      (fun i => (Rows.free_extends (R.test i) a).mp (e (.row a i)))
  exact fun j => ((diagonal n r).test_extends (L.test j)).mp (e (.outer j))

def step : Theory (CSS n (r+1)) where
  Key := TestIndex (shape n r) R.Key L.Key
  test := test R L
  fibrant h := h.fibrant
  valid := valid R L
  criterion := criterion R L

def theory : ∀ n r, Theory (CSS n r)
  | n, 0 => Theory.complete n
  | n, r+1 => step (theory n r) (theory (n+1) r)
termination_by _ r => r

end Presentation

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
