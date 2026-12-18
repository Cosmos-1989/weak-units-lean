module
public import WeakUnits.HornAttachment

@[expose] public section

/-! # Lifting relative cylinders by successively filling horns -/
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

def Chain (p : Map X Y) (U V : Sub K) := ∃ a : Below U V, Lifts p a

variable {p : Map X Y} (kf : Fills p)
include kf in
theorem sweep (n : Nat) :
    Chain p (stage n false (n+1)) (stage n false 0) ∧
      Chain p (stage n true 0) (stage n true (n+1)) := by
  suffices h : ∀ j, j ≤ n+1 →
      Chain p (stage n false j) (stage n false 0) ∧
      Chain p (stage n true 0) (stage n true j) from h _ (Nat.le_refl _)
  intro j
  induction j with
  | zero =>
    intro _
    have v (A : Sub (slab (simplex n))) : Chain p A A :=
      ⟨reflexive _, fun a _ e => ⟨a,rfl,e⟩⟩
    exact ⟨v _,v _⟩
  | succ j ih =>
    intro w
    obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := ih (Nat.le_of_succ_le w)
    have q := Nat.le_of_succ_le_succ w
    exact ⟨⟨_,lift_trans (tile_lifts kf false q) a⟩,
      ⟨_,lift_trans b (tile_lifts kf true q)⟩⟩

def key (s : Bool) : Fin 2 := if s then 1 else 0

theorem start (n) (s : Bool) : stage n s (if s then 0 else n+1) =
    (line (boundary n)).union (endAt (full _) (key s)) := by
  apply Sub.ext
  rintro m ⟨u,t⟩
  refine or_congr Iff.rfl ⟨fun h => ⟨trivial,Arrow.ext fun i g => ?_⟩,?_⟩
  · have a := h i g
    have := t.bound i g
    have := u.bound i g
    change test _ _ (u.atV i g) (t.atV i g) at a
    change t.atV i g = (key s).val
    cases s <;> simp [test,key] at a ⊢ <;> omega
  rintro ⟨_,e⟩ i g
  change t = const (key s) m at e
  subst t
  cases s <;> simp [test,key,const]

theorem finish (n) (s : Bool) : stage n s (if s then n+1 else 0) = line (full _) := by
  apply Sub.ext
  rintro m ⟨u,t⟩
  refine ⟨fun _ => trivial, fun _ => .inr (fun i g => ?_)⟩
  have := u.bound i g
  change test _ _ (u.atV i g) (t.atV i g)
  cases s <;> simp [test] <;> omega

include kf in
theorem trace (n : Nat) (i : Fin 2) : Lifts p (Track.includeEnd (Skeleta.attachBoundary n) i) := by
  obtain ⟨s,rfl⟩ : ∃ s, i = key s := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  have u : Chain p (stage n s (if s then 0 else n+1)) (stage n s (if s then n+1 else 0)) := by
    cases s
    · exact (sweep kf n).1
    exact (sweep kf n).2
  rw [start,finish] at u
  exact u.choose_spec

end Horn
end WeakUnits.Pasting
