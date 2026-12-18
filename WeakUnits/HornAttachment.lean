module
public import WeakUnits.HornIntersections

@[expose] public section

/-! # Horn attachments in the cylinder with a prescribed end -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

open Theta.Positive.Unital.Prism (duplicate time add_time)
open Skeleta (boundary)
open Track (slab line endAt)
variable {s : Bool} {v : Arrow m n} {t : Arrow m 1}

theorem forced (h : j ≤ n) {x : (slab (simplex n)).obj m}
    (a : (stage n s (offset s j)).has x)
    (b : ¬ (stage n s (offset (!s) j)).has x) :
    (tile n j).app (sum x.1 x.2) = x := by
  have y := a.resolve_left (fun p => b (.inl p))
  have no : ¬ ∀ i l, test s (offset (!s) j) (x.1.atV i l) (x.2.atV i l) :=
    fun t => b (.inr t)
  obtain ⟨k,z⟩ := Classical.not_forall.mp no
  obtain ⟨r,m⟩ := Classical.not_forall.mp z
  have o := y k r
  have c := x.2.bound k r
  apply right h
  all_goals
    intro i l w
    have v := y i l
    have g := x.2.bound i l
    rcases Nat.le_total i k with e|e
    · have := x.1.mono i k l r e
      have := x.2.mono i k l r e
      cases s <;> simp [test,offset] at m o v <;> omega
    · have := x.1.mono k i r l e
      have := x.2.mono k i r l e
      cases s <;> simp [test,offset] at m o v <;> omega

def attach (s : Bool) (h : j ≤ n) :
    Attachment (stage n s (offset (!s) j)) (stage n s (offset s j))
      (horn (n+1) (offset s j)) (full _) Unit where
  maps _ := tile n j
  old := grow _
  land _ u _ := hit s j u
  boundary _ u _ := meets h s u
  cover _ a b := ⟨(),_,trivial,forced h a b⟩
  separate _ _ x y _ _ _ _ e := ⟨rfl,(left h x).symm.trans
    ((congrArg (fun u => sum u.1 u.2) e).trans (left h y))⟩

theorem tile_lifts {p : Map X Y} (k : Fills p) (s : Bool) (h : j ≤ n) :
    Lifts p (grow (j := j) (n := n) s) :=
  lift_attach (attach s h) _ (k _ _ (Nat.zero_lt_succ _)
    (show offset s j ≤ n+1 by unfold offset; split <;> omega))

end Horn
end WeakUnits.Pasting
