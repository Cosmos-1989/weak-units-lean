module
public import WeakUnits.PinnedTranspose

@[expose] public section

/-! # Attached simplices together with their missing zeroth faces -/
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
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
variable {X Y : Space.{1} 1} {f : Hom X Y}
    {e : Hom (row 1) A} {v : Hom B Y}

def Full (u : Delta n m) := ∀ j, 0 < (j : Fin (m+1)).val → ∃ l, u.app l = j

def horn (m : Nat) : Part (row (m+2)) where
  has u := ¬ Full u
  stable _ _ _ h k := h (fun j d => ⟨_,(k j d).choose_spec⟩)

def hornEdge (m : Nat) : Hom (row 1) (horn m).obj where
  app x := ⟨(first (m+1)).app x,by
    intro t
    obtain ⟨j,h⟩ := t ⟨2,by omega⟩ (show 0 < 2 by decide)
    have u := congrArg Fin.val h
    change (0 : Fin (m+2)).val+(x.app j).val = 2 at u
    simp only [Fin.val_zero] at u
    omega⟩
  nat _ _ _ := rfl

abbrev Charts (B : Space.{0} 1) := ∀ m : Nat, Hom (row (m+2)) B → Prop

def Before (i : Hom A B) (C : Charts B) (m : Nat) (x : B.pt p k) :=
  (∃ y, i.app y = x) ∨
  ∃ n, n < m ∧ ∃ s : Hom (row (n+2)) B, C n s ∧ ∃ t, s.app t = x

structure Expansion (e : Hom (row 1) A) (i : Hom A B) (C : Charts B) : Prop where
  mono : Mono i
  edge : ∀ {m s}, C m s → (first (m+1)).comp s = e.comp i
  old : ∀ {m s}, C m s → ∀ {p k} (t : (row (m+2)).pt p k),
    ¬ Full t → Before i C m (s.app t)
  new : ∀ {m s}, C m s → ∀ {p k} (t : (row (m+2)).pt p k),
    Full t → ¬ Before i C m (s.app t)
  unique : ∀ {m s r}, C m s → C m r → ∀ {p k} (t u : (row (m+2)).pt p k),
    Full t → s.app t = r.app u → s = r ∧ t = u
  covers : ∀ {p k} (x : B.pt p k), ∃ m, Before i C m x

def Prescribed (f : Hom X Y) (v : Hom B Y) : Condition B X := fun x y => f.app y = v.app x

abbrev Label (f : Hom X Y) (v : Hom B Y) := Partial (Prescribed f v)

structure Stage (u : Hom A X) (f : Hom X Y) (v : Hom B Y)
    (i : Hom A B) (C : Charts B) (m : Nat) where
  lab : Label f v
  base : ∀ {p k} (x : A.pt p k), lab.graph (i.app x) (u.app x)
  dom : ∀ {p k} (x : B.pt p k), (∃ y, lab.graph x y) ↔ Before i C m x

end Pin

end MG

end
end WeakUnits.Rezk.Kan
