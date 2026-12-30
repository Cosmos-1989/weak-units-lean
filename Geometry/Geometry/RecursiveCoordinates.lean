module
public import Geometry.RecursiveRelativeCategory

@[expose] public section

/-! # An isomorphism of relative categories with the multisimplicial set presentation -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace RecursiveModel
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Spine

def asGrid (n : ℕ) : RelFun (category n) (tamsamani n) :=
  (flattening n).follow (rows_iso n).inverse

def readGrid (n : ℕ) : RelFun (tamsamani n) (category n) :=
  (toRows n).follow (flattening_iso n).inverse

theorem decode_encode (n : ℕ) :
    (asGrid n).follow (readGrid n) = RelFun.identity (category n) := by
  have e := congrArg (fun a => ((flattening n).follow a).follow (flattening_iso n).inverse)
    (rows_iso n).inv_forward
  exact e.trans (flattening_iso n).forward_inv

theorem encode_decode (n : ℕ) :
    (readGrid n).follow (asGrid n) = RelFun.identity (tamsamani n) := by
  have e := congrArg (fun a => ((toRows n).follow a).follow (rows_iso n).inverse)
    (flattening_iso n).inv_forward
  exact e.trans (rows_iso n).forward_inv

theorem diagrams (n : ℕ) : DiagramInverses (asGrid n) (readGrid n) := by
  unfold DiagramInverses
  rw [decode_encode,encode_decode]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem reverse (n : ℕ) : DiagramInverses (readGrid n) (asGrid n) := by
  unfold DiagramInverses
  rw [encode_decode,decode_encode]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem detects_grid (n : ℕ) : DetectsWeak (asGrid n) :=
  comp_detects (Multi.detects (flattening_iso n)) (inverse_detects (rows_iso n))

theorem detects_read (n : ℕ) : DetectsWeak (readGrid n) :=
  comp_detects (Multi.detects (rows_iso n)) (inverse_detects (flattening_iso n))

theorem laws (n : ℕ) : Rezk.WeakLaws (category n) :=
  pull_laws (detects_grid n) (tamsamani_laws n)

theorem ids (n : ℕ) : Rezk.Kan.MG.Ids (category n) :=
  pull_ids (detects_grid n) (tamsamani_ids n)

end RecursiveModel
end
end WeakUnits.Geometry.Multi.Iteration
