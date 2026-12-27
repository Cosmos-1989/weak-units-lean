module
public import WeakUnits.TileSlide

@[expose] public section

/-! # Extension of the displacement equations over empty intervals -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

variable {f : Subst G K}

namespace TileSlide
variable (s : TileSlide f x) {a b c u v t : Stage G}

theorem along (a b c : Tile G) (h : Suffix x (mul (cell a) (mul (cell b) (cell c)))) :
    mul (s.put (cell a) (mul (cell b) (cell c))) (s.put (cell b) (cell c)) =
      s.put (mul (cell a) (cell b)) (cell c) := by
  rcases join_cases b c with e|⟨v,q,e⟩
  · rw [e,Stage.zero] at h
    exact False.elim (h.good rfl)
  rw [e] at h ⊢
  rcases join_cases a v with t|⟨z,r,t⟩
  · exact False.elim (h.good t)
  rw [t] at h
  obtain ⟨u,p,_⟩ := v_reverse q r
  rw [Stage.down p]
  exact Stage.down (s.compose p q r h.sub)

theorem sequence (a b c : Stage G) (h : Suffix x (mul a (mul b c))) :
    mul (s.put a (mul b c)) (s.put b c) = s.put (mul a b) c := by
  cases a with
  | failed => exact False.elim (h.good rfl)
  | blank => rfl
  | cell a =>
    cases b with
    | failed => exact False.elim (h.good rfl)
    | blank => exact Stage.right _
    | cell b =>
      cases c with
      | failed => exact False.elim (h.good rfl)
      | cell c => exact s.along a b c h
      | blank =>
        rw [Stage.right] at h ⊢
        rcases join_cases a b with e|⟨z,p,e⟩
        · exact False.elim (h.good e)
        rw [e] at h ⊢
        exact Stage.down (s.close p h.sub)

def slide : Slide f x :=
  ⟨s.lead,s.put,s.start,rfl,fun _ _ => rfl,s.fixed,s.face,s.sequence,fun a b _ => s.positive a b⟩

end TileSlide

end Panel

end
end WeakUnits.Cells.Plane
