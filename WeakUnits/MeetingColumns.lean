module
public import WeakUnits.WreathAmalgam

@[expose] public section

/-! # The exact intersection of the two horizontal input columns -/

namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath Rect
open Pasting (Arrow)
noncomputable section

namespace Joining
variable {C : Cat} {W : Wide C} {o x y z : C.Obj}
    {l r : C.hom o x} {p q : C.hom x y} {X Y : Shape C}

def Meets (l r : C.hom o x) (p q : C.hom x y) : Prop :=
  ∀ {z} (f g : C.hom z x), C.mul f p = C.mul g q →
    ∃ h : C.hom z o, C.mul h l = f ∧ C.mul h r = g

theorem via_point (f : Hom X (susp x)) (k : Nat) (hk : k ≤ 1)
    (c : ∀ i hi, f.outer.atV i hi = k) :
    mul ((wreath C).last X) (vertex (susp x) k hk) = f := by
  refine Hom.ext (Arrow.ext fun i h => (c i h).symm) ?_
  intro i j h _
  exact (Nat.not_lt_of_ge h.1 h.2).elim

theorem meet_zero (x : C.Obj) :
    Meets (C := wreath C) (target x) (source x) (Strings.column (block 2 x) (0 : Fin 2))
      (Strings.column (block 2 x) (1 : Fin 2)) := by
  intro B f g e
  change Shape C at B
  change Hom B (susp x) at f g
  have t (i) (h : i ≤ B.len) : 0 + f.outer.atV i h = 1 + g.outer.atV i h :=
    congrArg (fun a : Hom B (block 2 x) => a.outer.atV i h) e
  refine ⟨(wreath C).last B,via_point f 1 (Nat.le_refl _) ?_,via_point g 0 (Nat.zero_le _) ?_⟩
  all_goals
    intro i h
    have u : f.outer.atV i h ≤ 1 := f.outer.bound i h
    have v := t i h
    omega

end Joining
end
end WeakUnits.Theta.Positive
