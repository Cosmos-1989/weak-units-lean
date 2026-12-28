module
public import Geometry.PrismOnTuples

@[expose] public section

/-! # A full simplicial subcomplex contains all families with specified vertices -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings)
open MG (endsOf)
open SSet (π₀ Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}
open Large (encode decode)
open Joyal.Prism (endAt)
open Joyal (full full_at fullLift fullLift_ι)
variable {P : X _⦋0⦌ → Prop} {v : Vertices (full P : SSet) m}

theorem vertex_index (z : (Δ[m] : SSet.{1}) _⦋0⦌) :
    ∃ i : Fin (m+1), z = encode (stationary i 0) := by
  refine ⟨(decode z).app 0, ?_⟩
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  fin_cases j
  rfl

variable {K : SSet.{1}} {u : Δ[m] ⊗ K ⟶ X}

theorem Fixed.lands (h : Fixed (images (full P).ι v) u)
    (z : (Δ[m] ⊗ K) _⦋0⦌) : P (u.app _ z) := by
  obtain ⟨s,t⟩ := z
  obtain ⟨i,rfl⟩ := vertex_index s
  have e := h.app i t
  rw [Delta.to_zero (Delta.ident 0) |>.symm, cut_id] at e
  exact (congrArg P e).mpr (full_at (v i))

def Fixed.liftFull (h : Fixed (images (full P).ι v) u) :
    Δ[m] ⊗ K ⟶ (full P : SSet) := fullLift (P := P) u h.lands

theorem Fixed.liftFull_ι (h : Fixed (images (full P).ι v) u) :
    h.liftFull ≫ (full P).ι = u := rfl

theorem Fixed.in_full (h : Fixed (images (full P).ι v) u) : Fixed v h.liftFull := by
  intro i
  apply (cancel_mono (full P).ι).mp
  rw [Category.assoc, h.liftFull_ι, h i]
  rfl

theorem full_extension (v : Vertices (full P : SSet) m) (u : Δ[m] ⊗ K ⟶ X)
    (h : Fixed (images (full P).ι v) u) :
    ∃! g : Δ[m] ⊗ K ⟶ (full P : SSet), Fixed v g ∧ g ≫ (full P).ι = u :=
  ⟨h.liftFull, ⟨h.in_full, h.liftFull_ι⟩, fun _ b =>
    (cancel_mono (full P).ι).mp (b.2.trans h.liftFull_ι.symm)⟩

end
end WeakUnits.Geometry.Rectangular
