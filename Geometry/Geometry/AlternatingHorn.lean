module
public import Geometry.AlternatingFaces

@[expose] public section

/-! # The faces of each new alternating simplex above the first edge -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open Tamsamani (Delta)
open Large (simplex delta)
open Rezk.Kan.Rows (skip)
open Rezk.Kan.MG.Pin (Full)
open Rezk.Kan.MG.Pin.Alternating (Same rigid shorten rank)
open SimplicialHo (interval arc)
namespace Alternating
variable {k l r : ℕ}

def rim (x : X _⦋n+1⦌) : Faces X (0 : Fin (n+3)) :=
  fun j hj => cut X (compressed j hj) x

theorem double_skip {j k : Fin (n+3)} (e : j < k) :
    (skip (k.pred (Fin.ne_zero_of_lt e))).comp (skip j) =
      (skip (j.castPred (Fin.ne_last_of_lt e))).comp (skip k) := by
  have t : ∀ (a : Fin (n+2)) (b : Fin (n+3)),
      delta (SimplexCategory.δ a ≫ SimplexCategory.δ b) = (skip a).comp (skip b) := by
    intro a b
    rw [← simplex_skip, ← simplex_skip]
    rfl
  rw [← t, ← t]
  let i := j.castPred (Fin.ne_last_of_lt e)
  have l : i.castSucc = j := Fin.castSucc_castPred _ _
  have h := SimplexCategory.δ_comp_δ' (i := i) (j := k) (by rwa [l])
  exact congrArg delta (h.trans (congrArg (fun q =>
    SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt e)) ≫ SimplexCategory.δ q) l)).symm

theorem rim_ok {x : X _⦋n+1⦌} (u : Consistent X x) : Compatible (rim (X := X) x) := by
  apply compatible.mpr
  intro j k hj hk e
  unfold rim
  rw [← cut_face, ← cut_face,cut_comp,cut_comp]
  apply u
  intro b
  refine (compressed_parity j hj _).symm.trans (Eq.trans ?_ (compressed_parity k hk _))
  exact congrArg (fun d : Delta n (n+2) => (d.app b).val % 2) (double_skip e)

theorem last_eq {x : X _⦋n+1⦌} (u : Consistent X x) :
    baseFace (i := (0 : Fin (n+2))) (rim (X := X) x) = x := by
  refine Eq.trans (u _ (Delta.ident _) ?_) (cut_id x)
  intro j
  refine (compressed_parity (Fin.last (n+2)) (by simp) j).symm.trans ?_
  simp only [skip,Delta.ident,id]
  rw [Fin.val_last,ite_eq_left j.isLt]

theorem rim_base {x : X _⦋n+1⦌} (g : interval ⟶ Y)
    (r : p.app _ x = g.app _ (zig (n+1))) (j : Fin (n+3)) (hj : j ≠ 0) :
    p.app _ (rim (X := X) x j hj) = Y.δ j (g.app _ (zig (n+2))) := by
  unfold rim
  rw [cut_map,r,← cut_map,← cut_face,← cut_map,cut_zig (compressed_parity j hj)]

end Alternating
end
end WeakUnits.Geometry.Joyal
