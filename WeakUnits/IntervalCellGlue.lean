module
public import WeakUnits.IntervalCellLift

@[expose] public section

/-! # Gluing a new prism tile to the previous stage -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Tile
open Repeat Axis
variable {i : Fin (m+1)} {t : Delta n 1} {u : Delta n m} {r : Nat}
variable {V : Part T} {u₀ : Hom (Prism m V.obj) Z} {b₀ : Hom (tensor m T) Z}

variable {g : Patch (i.val+1) u₀ b₀}

def Cell.paste (w : Cell i g) (t : Delta n 1) (u : Delta n m) (_ : Above i.val t u)
    (x : T.pt () k) : Z.pt (key n) k :=
  if e : Above (i.val+1) t u then g.app t u e x
  else w.hom.app (p := key n) (k := k) (code t u,x)

theorem Cell.prior_eq (w : Cell i g) (h : Above i.val t u) (e : Above (i.val+1) t u)
    (x : T.pt () k) : w.paste t u h x = g.app t u e x := dite_eq_left e

theorem Cell.new_eq (w : Cell i g) (h : Above i.val t u) (l : Left i t u)
    (x : T.pt () k) :
    w.paste t u h x = w.hom.app (p := key n) (k := k) (code t u,x) := by
  unfold paste
  split
  · rename_i e
    have c : u.comp (cutAt i) = t := by
      have a := time_code h l
      rw [previous e l] at a
      exact a
    rw [previous e l, w.prior]
    subst t
    rfl
  rfl

def Cell.grow (w : Cell i g) : Patch i.val u₀ b₀ where
  app := w.paste
  nat a s t u h x := by
    rcases divide h with e | l
    · rw [w.prior_eq _ (e.move a), w.prior_eq _ e]
      exact g.nat a s t u e x
    rw [w.new_eq _ (l.move a),w.new_eq _ l]
    exact w.hom.nat (op a) s (code t u,x)
  base u h x := by
    have e : Above (i.val+1) (atTime 0 _) u := fun _ j => (Nat.zero_ne_one j).elim
    rw [w.prior_eq _ e]
    exact g.base u e x
  wall t u h x := by
    rcases divide h with e | l
    · rw [w.prior_eq _ e]
      exact g.wall t u e x
    rw [w.new_eq _ l,w.wall,time_code h l,row_code h l]
  mark j h x := by
    rcases divide h with e | l
    · rw [w.prior_eq _ e]
      exact g.mark j e x
    have a : i.val ≤ j.val := h 1 rfl
    have b : j.val ≤ i.val := l 0 rfl
    have e : j = i := Fin.ext (by omega)
    subst j
    rw [w.new_eq _ l,code_cross]
    exact w.marked x

end Tile

end MG

end
end WeakUnits.Rezk.Kan
