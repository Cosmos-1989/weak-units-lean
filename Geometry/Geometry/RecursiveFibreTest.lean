module
public import Geometry.TopComponentTest

@[expose] public section

/-! # Strict and derived recursion on all parallel boundaries down to sets of components -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForRecursiveFibreTest : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

open Theta.Positive.Rect.Multi (Fold Onto TopHoms truncated_iff)
open Index (onFibre onDerived)
variable {n : ℕ} {X Z : Full (product (n+1))} (p : X ⟶ Z)

/-- The flag specifies whether to resolve the tuple point before taking the pullback. -/
abbrev Method := Bool

abbrev Method.strict : Method := false
abbrev Method.derived : Method := true

abbrev objects (n : ℕ) : (Shape (product (n+1)))ᵒᵖ := op (0,(product n).pt)
abbrev bottom : (Shape (product 0))ᵒᵖ := op ()

abbrev Pair (X : Full (product (n+1))) := Tuple.Points (C := product n) (read X) 1

abbrev image (z : Pair X) : Pair Z := Tuple.send (readMap p) z

def next (b : Method) (X : Full (product (n+1))) (z : Pair X) : Full (product n) :=
  match b with
  | false => fibre X z
  | true => resolvedFibre X z

def action (b : Method) (z : Pair X) : next b X z ⟶ next b Z (image p z) := by
  cases b
  · exact onFibre (mapped (I := product n) p z)
  · exact onDerived (mapped (I := product n) p z)

/-- At each stage take all pairs in the source. Recursion may use either
strict or derived fibres. Only surjectivity and bijectivity of maps of sets
are tested. -/
def Recursive (b : Method) : ∀ (k : ℕ) {F G : Full (product k)}, (F ⟶ G) → Prop :=
  fun k => Nat.rec (motive := fun d => ∀ {F G : Full (product d)}, (F ⟶ G) → Prop)
  (fun {_ _} u => Function.Bijective (SSet.mapπ₀ (u.app bottom)))
  (fun k recTest {F _} u => Function.Surjective (SSet.mapπ₀ (u.app (objects k))) ∧
      ∀ z : Pair F, recTest (action u b z)) k

theorem lower (b : Method) (h : iterated (n+1) X) (z : Pair X) :
    iterated n (next b X z) := by
  cases b
  · exact (tuple_comparison X z h).fixed
  · exact (tuple_comparison X z h).derived

theorem base {F G : Full (product 0)} (u : F ⟶ G) (b : Method)
    (h : iterated 0 F) (k : iterated 0 G) :
    pointwise _ u ↔ Recursive b 0 u := by
  have ht : Pasting.Truncated (fromSet (F.obj bottom)) :=
    ((Theta.Positive.Rect.Multi.truncated_iff (n := 0) _).mp (((iterated_description 0).objects _).mp h)).2
  have kt : Pasting.Truncated (fromSet (G.obj bottom)) :=
    ((Theta.Positive.Rect.Multi.truncated_iff (n := 0) _).mp (((iterated_description 0).objects _).mp k)).2
  rw [pointwise_fibrant _ ((iterated_description 0).fibrant h)
    ((iterated_description 0).fibrant k)]
  exact ⟨fun v => (zero _ ht kt).mp (v ()),fun e _ => (zero _ ht kt).mpr e⟩

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
