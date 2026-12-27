module
public import Geometry.CoherentInverses
public import Geometry.HornTransfer
public import WeakUnits.IntervalTiles

@[expose] public section

/-! # The successive horns in the cylinder over a simplex boundary -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open Tamsamani (Delta)
open Large (simplex delta encode decode)
open Rezk.Kan.MG.Tile (Above Left divide tickAt code time_code row_code)
open Rezk.Kan.MG.Repeat (dup)
open Alternating (cut cut_comp cut_id cut_map cut_face)
namespace Prism
variable {k l r : ℕ} {t : Delta k 1} {s : Delta k m} {j : Fin (m+1)}

def Region (r : ℕ) (t : Delta k 1) (s : Delta k m) :=
  (¬ Function.Surjective s.app) ∨ Above r t s

theorem Region.pull (u : Region r t s) (d : Delta l k) :
    Region r (d.comp t) (d.comp s) := by
  rcases u with u|u
  · exact .inl fun e => u fun b => ⟨_,(e b).choose_spec⟩
  exact .inr (u.move d)

theorem Region.weaken (u : Region (r+1) t s) : Region r t s :=
  u.imp_right fun h b p => Nat.le_of_succ_le (h b p)

theorem Region.split (u : Region j.val t s) :
    Region (j.val+1) t s ∨ Above j.val t s ∧ Left j t s := by
  rcases u with u|u
  · exact .inl (.inl u)
  rcases divide u with a|b
  · exact .inl (.inr a)
  exact .inr ⟨u,b⟩

theorem on_tile (j : Fin (m+1)) (d : Delta k (m+1)) :
    Above j.val (d.comp (tickAt j)) (d.comp (dup j)) ∧
    Left j (d.comp (tickAt j)) (d.comp (dup j)) := by
  constructor <;> intro b h <;>
    simp only [Delta.comp,tickAt,dup] at h ⊢ <;> split at h <;> split <;> simp_all
  omega

theorem old_of_miss (j : Fin (m+1)) (d : Delta k (m+1))
    (a : Fin (m+2)) (v : a ≠ j.castSucc) (h : ∀ b, d.app b ≠ a) :
    Region (j.val+1) (d.comp (tickAt j)) (d.comp (dup j)) := by
  have ne : a.val ≠ j.val := fun t => v (Fin.ext t)
  by_cases e : a.val = j.val+1
  · right
    intro b w
    have p := h b
    simp only [Delta.comp,tickAt,dup] at w ⊢
    split at w <;> split <;> first | contradiction | omega
  left
  intro onto
  let c : Fin (m+1) := ⟨if a.val < j.val then a.val else a.val-1,by split <;> omega⟩
  obtain ⟨b,u⟩ := onto c
  apply h b
  apply Fin.ext
  have k := congrArg Fin.val u
  change (if (d.app b).val ≤ j.val then (d.app b).val else (d.app b).val-1) =
    (if a.val < j.val then a.val else a.val-1) at k
  split at k <;> split at k <;> omega

theorem misses_of_old (j : Fin (m+1)) (d : Delta k (m+1))
    (h : Region (j.val+1) (d.comp (tickAt j)) (d.comp (dup j))) :
    ∃ a : Fin (m+2), a ≠ j.castSucc ∧ ∀ b, d.app b ≠ a := by
  rcases h with h|h
  · obtain ⟨a,w⟩ := not_forall.mp h
    let i : Fin (m+2) := ⟨if a.val < j.val then a.val else a.val+1, by split <;> omega⟩
    refine ⟨i,?_,?_⟩
    · apply Fin.ne_of_val_ne
      simp only [i,Fin.val_castSucc]
      split <;> omega
    intro b r
    apply w
    refine ⟨b,?_⟩
    apply Fin.ext
    simp only [Delta.comp,r,dup,i]
    split <;> split <;> omega
  refine ⟨j.succ,by apply Fin.ne_of_val_ne; simp,?_⟩
  intro b r
  have t := h b (by simp [Delta.comp,r,tickAt])
  simp [Delta.comp,r,dup] at t

end Prism
end
end WeakUnits.Geometry.Joyal
