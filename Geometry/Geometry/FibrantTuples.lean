module
public import Geometry.InnerTupleSquare
public import Geometry.FibrantPullback

@[expose] public section

/-! # Fibrancy of the row and product in the inner injective model -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
open Presented (fibrantDiagrams)
variable {I : Theta.Cat} {A B : Full I} (Y : Full (delta I)) (m : ℕ)

theorem row_fibrant (h : Fibrant Y) : Fibrant (row Y m) :=
  (fibrant_iff _).mpr (Prolong.row_injective
    ((Prolong.Full.forms I).restrict_fibrant ((fibrant_iff _).mp h)) m)

theorem product_fibrant {J : Type} (R : J → Full I) (P : Presented I) (h : ∀ j, P.models (R j)) :
    P.models (∏ᶜ R) := by
  apply (Recognition.terminal_iff P _).mp
  intro X Z u m
  constructor
  intro s t _
  have ext (j : J) : ∃ x : Z ⟶ R j, u ≫ x = s ≫ Pi.π R j := by
    have v : HasLiftingProperty u (terminal.from (R j)) :=
      (Recognition.terminal_iff P _).mpr (h j) u m
    have q : CommSq (s ≫ Pi.π R j) u (terminal.from (R j)) t := ⟨by subsingleton⟩
    exact ⟨q.lift,q.fac_left⟩
  choose g e using ext
  refine ⟨⟨Pi.lift g,?_,by subsingleton⟩⟩
  apply Pi.hom_ext
  intro j
  simp [e]

theorem vertices_fibrant (h : Fibrant Y) : Fibrant (vertices Y m) :=
  product_fibrant _ (fibrantDiagrams I) (fun _ => row_fibrant Y 0 h)

theorem input (h : Fibrant Y) : letI := model (fibrantDiagrams I)
    IsFibrant (row Y m) ∧ IsFibrant (vertices Y m) ∧ Fibration (evaluate Y m) :=
  ⟨(Recognition.fibrant _ _).mpr (row_fibrant Y m h),
    (Recognition.fibrant _ _).mpr (vertices_fibrant Y m h),fibration Y m h⟩

end
end WeakUnits.Geometry.Sites.InnerTuples
