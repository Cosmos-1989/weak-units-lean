module
public import WeakUnits.SlidingHomotopy
public import WeakUnits.PlanarFactors

@[expose] public section

/-! # Local sufficient equations for sliding through nonempty vertical factors -/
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

theorem Suffix.sub (p : Suffix x (cell y)) : Subword y x := by
  obtain ⟨a,h⟩ := p
  cases a with
  | blank => rw [Stage.left] at h; cases h; exact .refl _
  | failed => contradiction
  | cell a => exact .right (Stage.factor h)

/-- The head is allowed to be empty. All remainders and all
    products between displaced cuts must be genuine tiles. -/
structure TileSlide (f : Subst G K) (x : Tile G) where
  head : Tile G → Stage K
  rest : Tile G → Tile K
  between : Tile G → Tile G → Tile K
  start : head x ≠ blank
  after : ∀ {a b c}, Vt a b c → Subword c x → head c = blank → head b = blank
  total : ∀ {a}, Subword a x → mul (head a) (cell (rest a)) = cell (f.act a)
  extend : ∀ {a b c}, Vt a b c → Subword c x →
    mul (cell (f.act a)) (head b) = mul (head c) (cell (between a b))
  close : ∀ {a b c}, Vt a b c → Subword c x → Vt (between a b) (rest b) (rest c)
  compose : ∀ {a b c u v z}, Vt a b u → Vt b c v → Vt a v z → Subword z x →
    Vt (between a v) (between b c) (between u c)

namespace TileSlide
variable (s : TileSlide f x) {a b c u v t : Stage G}

def lead : Stage G → Stage K
  | blank => blank
  | cell y => s.head y
  | failed => failed

def put : Stage G → Stage G → Stage K
  | blank, _ => blank
  | cell y, blank => cell (s.rest y)
  | cell y, cell z => cell (s.between y z)
  | _, _ => failed

theorem positive (a : Tile G) (b : Stage G) : s.put (cell a) b ≠ blank := by
  cases b <;> intro h <;> contradiction

theorem face (a b : Stage G) (h : Suffix x (mul a b)) :
    mul (mapped f a) (s.lead b) = mul (s.lead (mul a b)) (s.put a b) := by
  cases a with
  | blank => rw [mapped,Stage.left,Stage.left,put,Stage.right]
  | failed => exact False.elim (h.good rfl)
  | cell a =>
    cases b with
    | blank =>
      rw [Stage.right] at h ⊢
      exact (s.total h.sub).symm
    | failed => exact False.elim (h.good rfl)
    | cell b =>
      rcases join_cases a b with t | ⟨z,p,t⟩
      · exact False.elim (h.good t)
      rw [t] at h ⊢
      exact s.extend p h.sub

theorem end_fixed (a b : Stage G) (h : Suffix x (mul a b)) (e : s.lead (mul a b) = blank) :
    s.lead b = blank := by
  cases a with
  | blank => exact e
  | failed => exact False.elim (h.good rfl)
  | cell a =>
    cases b with
    | blank => rfl
    | failed => exact False.elim (h.good rfl)
    | cell b =>
      rcases join_cases a b with t | ⟨z,p,t⟩
      · exact False.elim (h.good t)
      rw [t] at h e
      exact s.after p h.sub e

theorem fixed (a b : Stage G) (h : Suffix x (mul a b)) (e : s.lead (mul a b) = blank) :
    s.lead b = blank ∧ s.put a b = mapped f a := by
  have r := s.end_fixed a b h e
  have t := s.face a b h
  rw [e,r,Stage.left,Stage.right] at t
  exact ⟨r,t.symm⟩

end TileSlide

end Panel

end
end WeakUnits.Cells.Plane
