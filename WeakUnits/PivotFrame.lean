module
public import WeakUnits.OutputHeights

@[expose] public section

/-! # The chosen branch and the frame of a displaced cut -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Ribbon
open PathCode Paths Paths.Shield Triple
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {x y z a b c u v w : Tile G} {R : Amount G}
    {i j k m n : Nat} {l r t : Flank G} {A B C F P Q T L J : Triple (Adjoin G)}
    {d e g f h : Tile (Adjoin G)}

/-- The amount of padding and each height are computed from the original word. -/
structure Pivot (G : (paths E).Ends → Type) where
  word : Tile G
  first : Sigma G
  last : Sigma G
  protectedPair : Pair (widths E) word first last

namespace Pivot
variable (s : Pivot G) {X Y Z W : Triple G}

open Band Adjoin

abbrev M := area s.word + 2
abbrev padding := policy (widths E) s.word s.first s.last s.M
abbrev subst := pad s.padding
abbrev label := ink s.first true
abbrev depthAt (x : Tile G) := height (widths E) s.word s.first x
abbrev active (x : Tile G) := Present x s.first

theorem M_pos : 0 < s.M := Nat.zero_lt_succ _

theorem height_bound (p : Subword x s.word) : 0 < s.depthAt x ∧ s.depthAt x < s.M :=
  height_bounds _ _ p

theorem upper (p : Vt a b c) (h : Subword c s.word) (t : s.active b) :
    s.depthAt c < s.depthAt b := height_up p h t

theorem connected : s.active s.word := s.protectedPair.order.first

theorem simple (p : Subword x s.word) : Simple x := s.protectedPair.simple.subword p

theorem left_plain (p : H a b c) (u : Subword c s.word) (v : s.active b) : Plain s.padding a :=
  s.protectedPair.plain_left s.M_pos u p v

theorem right_plain (p : H a b c) (u : Subword c s.word) (v : s.active a) : Plain s.padding b :=
  s.protectedPair.plain_right s.M_pos u p v

def filled (i : Nat) (A : Triple (Adjoin G)) : Triple (Adjoin G) :=
  ⟨A.left,Back.cap s.label i A.mid,A.right⟩

theorem filled_input (i : Nat) (A : Triple (Adjoin G)) :
    (s.filled i A).mid.src = A.mid.src := (Back.capped _ _ _).ends.1

theorem align_iff : Aligned X (s.filled i A) ↔ Aligned X A := by
  constructor
  · intro k
    exact ⟨k.left,k.mid.trans (s.filled_input i A),k.right⟩
  intro k
  exact ⟨k.left,k.mid.trans (s.filled_input i A).symm,k.right⟩

def route (x : Tile G) (A : Triple (Adjoin G)) :=
  AtInputs (widths E) x s.first (width (widths E) (inputs A.left)) ((widths E).len A.mid.src)

theorem route_filled (i : Nat) : s.route x (s.filled i A) ↔ s.route x A := by
  unfold route
  rw [s.filled_input]
  exact Iff.rfl

theorem frame_left (i : Nat) (u : AddLeft d A B) :
    AddLeft d (s.filled i A) (s.filled i B) :=
  ⟨u.side,congrArg (Back.cap s.label i) u.mid,u.kept⟩

theorem frame_right (i : Nat) (u : AddRight A d B) :
    AddRight (s.filled i A) d (s.filled i B) :=
  ⟨u.kept,congrArg (Back.cap s.label i) u.mid,u.side⟩

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
