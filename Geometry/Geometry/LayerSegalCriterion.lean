module
public import Geometry.LayerIsomorphism

@[expose] public section

/-! # The recursive object condition with a single Segal map in each degree -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer
variable {A B : Rows (n+1)}

/-- The hypotheses prior to requiring the Segal maps to be equivalences. -/
structure Inner (A : Rows (n+1)) : Prop where
  zero : Discrete (((layers n).obj A).obj (op ⦋0⦌))
  each : ∀ m : ℕ, admissible n (((layers n).obj A).obj (op ⦋m⦌))

namespace Inner
variable (h : Inner A)

theorem lower (m : ℕ) (h : Inner A) : T (layer (expand A) m) :=
  (tuples_iff _).mp (h.each m)

theorem planar (h : Inner A) : Globular (expand A) :=
  globular_of_rows A h.zero h.each

theorem atTuple (h : Inner A) (t : Tuple (expand A) m) : T (fibre (expand A) t) :=
  (split_iff (splitLayer h.planar m)).mpr (h.lower m) t

theorem strings (h : Inner A) (m : ℕ) : T (Recursive.strings (expand A) m) :=
  (split_iff (sumSplit _)).mp (fun t =>
    product_T (A := edgeFibre t) (List.finRange m) (fun i => List.mem_finRange i)
      (fun i => h.atTuple (t ∘ (spineEdge i).app)))

def comparison (h : Inner A) (m : ℕ) :
    ((layers n).obj A).obj (op ⦋m⦌) ⟶ atZero (Recursive.strings (expand A) m) :=
  onZero (Recursive.segal h.planar m)

theorem detects (h : Inner A) (m : ℕ) :
    maps n (h.comparison m) ↔ DK (Recursive.segal h.planar m) :=
  zero_detects ((tuples_iff _).mpr (h.lower m)) ((tuples_iff _).mpr (h.strings m)) _

end Inner

theorem inner (a : admissible (n+1) A) : Inner A := by
  have w := (criterion _).mp ((tuples_iff _).mp a)
  exact ⟨discrete A w.1,fun m => (tuples_iff _).mpr (w.2.1 m)⟩

theorem rows_iff (A : Rows (n+1)) :
    admissible (n+1) A ↔ ∃ h : Inner A, ∀ m : ℕ, maps n (h.comparison m) := by
  constructor
  · intro a
    obtain ⟨g,_,v⟩ := (show ∃ g : Globular (expand A), (∀ m, T (layer (expand A) m)) ∧
      (∀ m, DK (Recursive.segal g m)) by
        have h := (tuples_iff _).mp a
        rwa [T] at h)
    exact ⟨inner a,fun m => ((inner a).detects m).mpr (v m)⟩
  rintro ⟨h,v⟩
  apply (tuples_iff _).mpr
  rw [T]
  exact ⟨h.planar,h.lower,fun m => (h.detects m).mp (v m)⟩

end
end WeakUnits.Geometry.Multi.Iteration
