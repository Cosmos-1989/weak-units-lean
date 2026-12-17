module
public import WeakUnits.NerveDegeneracy
public import WeakUnits.TopNerve

@[expose] public section

/-! # The ordinary nerve on Θ₁ -/
namespace WeakUnits.Interval
open Theta Pasting Theta.Collapse
abbrev OrdinalShape := Shape base

namespace OrdinalShape
variable {X Y : OrdinalShape} {A B : Type} {m n : Nat}
def std (n : Nat) : OrdinalShape := ⟨n,fun _ => ()⟩
def map (X Y : OrdinalShape) (f : Arrow X.len Y.len) : Hom X Y := ⟨f,fun _ _ _ => ()⟩
theorem of_len (X : OrdinalShape) : std X.len = X := rfl
theorem ext {f g : Hom X Y} (h : f.outer = g.outer) : f = g :=
  Hom.ext h (fun _ _ _ _ => rfl)

theorem active_iff (f : Hom X Y) :
    (Support.thetaSystem 1).active f ↔ Support.Ordinal.Active f.outer :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ _ _ => trivial⟩⟩

theorem inert_iff (f : Hom X Y) :
    (Support.thetaSystem 1).inert f ↔ Support.Ordinal.Inert f.outer :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ _ _ => trivial⟩⟩

end OrdinalShape
variable {C : Type} {A : Category C} {X Y : OrdinalShape}

noncomputable def ordinary (A : Category C) : Site.SetPre (theta 1) where
  obj x := Chain A (Shape.len x)
  res f p := p.res (Hom.outer f)
  ident _ := rfl
  comp _ _ _ := rfl

theorem ordinary_iff {p : Chain A X.len} :
    Nondegenerate (Support.thetaSystem 1) (ordinary A) (x := X) p ↔ p.Positive := by
  constructor
  · intro h i e
    have u : OrdinalShape.map X X (merge i) = Theta.unit X :=
      (thetaClosed 1).stabilizer h (f := OrdinalShape.map X X (merge i)) (p.repeat e)
    exact merge_diff i (congrArg Hom.outer u)
  intro h
  apply detected (thetaClosed 1)
  intro f e
  change Hom X X at f
  change p.res f.outer = p at e
  apply OrdinalShape.ext
  apply Classical.byContradiction
  intro n
  obtain ⟨i,u⟩ := Wreath.repeat_slot f.outer n
  have k := p.constant (i := i) (f := f.outer) u
  rw [e] at k
  exact h i k

end WeakUnits.Interval
