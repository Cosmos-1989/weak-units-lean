module
public import WeakUnits.InjectiveTheory
public import WeakUnits.FreeRowMapping
public import WeakUnits.SpineGenerators
public import WeakUnits.InnerClosed

@[expose] public section

/-! # Presentations on products of simplex categories by induction on dimension -/

namespace WeakUnits.Theta.Positive.Rect.Multi
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
open Prolong.Full (rows Regular)
open Prolong.Full.InnerIndex (lane)
noncomputable section
variable {n : Nat} {P : Class n} {V : Pre (product n)}
namespace Presentation

theorem close {U : Pre (product (n+1))} (h : InnerClosed U)
    (e : Outer.CompleteSegal (extension U)) : Fold (n+1) U := by
  let i := Prolong.index (theta n)
  let j := higher n
  let c := (i.represented (j.rightObj U)).compose (j.represented U)
  exact forward e h.injective (evaluation U) (c.equivalent (OuterStep.comparison_equiv h))

/-- The zero-dimensional index needs no extra row tests. -/
def base {Q : Class 0} (L : Theory Q.contains) : Theory Q.member where
  Key := L.Key
  test i := (rho 0).pullTest (L.test i)
  fibrant h := h.1
  valid h i := (rho 0).test_valid _ (L.valid h.2 i)
  criterion k e := ⟨k,L.criterion ((rho 0).right_fibrant k)
    (fun i => ((rho 0).test_extends _).mp (e i))⟩

variable {Q : Class (n+1)} (R : Theory (Fold n)) (L : Theory Q.contains)

inductive Key (n : Nat) (I J : Type)
  | row (b : Nat) (i : I)
  | globular (t : (product n).Obj) (m : Nat)
  | spine (a : Nat) (t : (product n).Obj) (m : Nat)
  | outer (i : J)

def test : Key n R.Key L.Key → Test (product (n+1))
  | .row b i => Rows.freeTest b (R.test i)
  | .globular t m => Tests.globular t m
  | .spine a t m => Tests.Spine.test a t m
  | .outer j => (rho (n+1)).pullTest (L.test j)

variable {U : Pre (product (n+1))}

theorem valid (h : Q.member U) (i : Key n R.Key L.Key) :
    TrivialFibration ((test R L i).inc.into U) := by
  cases i with
  | row b j => exact Rows.free_valid _ _ (R.valid (h.1.row b) j)
  | globular t m => exact Tests.globular_valid h.1.injective h.1.1.zero t m
  | spine a t m => exact Tests.Spine.valid h.1.injective h.1.1.spines a t m
  | outer j => exact (rho (n+1)).test_valid _ (L.valid h.2 j)

theorem criterion (k : InjectiveFibrant U) (l : ∀ i, Extends (test R L i).inc U) :
    Q.member U := by
  have r : Regular (C := product n) U :=
    ⟨k,Tests.globular_criterion k (fun t m => l (.globular t m)),
      Tests.Spine.criterion k (fun a t m => l (.spine a t m))⟩
  have h : InnerClosed U :=
    ⟨r,fun b => R.criterion (Prolong.row_injective r.fibrant b)
      (fun i => (Rows.free_extends (R.test i) b).mp (l (.row b i)))⟩
  have a : Q.contains (extension U) := L.criterion ((rho (n+1)).right_fibrant k)
    (fun j => ((rho (n+1)).test_extends (L.test j)).mp (l (.outer j)))
  exact ⟨close h (Q.complete a),a⟩

def step : Theory Q.member where
  Key := Key n R.Key L.Key
  test := test R L
  fibrant h := h.1.injective
  valid := valid R L
  criterion := criterion R L

theorem unrestricted (V : Pre (product n)) : (all n).member V ↔ Fold n V :=
  ⟨fun k => k.1,fun k => ⟨k,k.extend⟩⟩

def folded : (n : Nat) → Theory (Fold n)
  | 0 => .basic _
  | n+1 => (step (folded n) (Theory.complete (n+1))).change unrestricted

def grid : ∀ {n : Nat} {P : Class n}, Theory P.contains → Theory P.member
  | 0, _, L => base L
  | n+1, _, L => step (folded n) L

def top (n : Nat) : Theory (truncated n).member := grid (Theory.truncated n)

end Presentation
end
end WeakUnits.Theta.Positive.Rect.Multi
