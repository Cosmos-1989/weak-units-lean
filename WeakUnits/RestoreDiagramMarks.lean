module
public import WeakUnits.SemanticMarks

@[expose] public section

/-! # Restoring arbitrary index marks along a zigzag of weak changes -/
namespace WeakUnits.Rezk.Kan.MG.Closure
open Ordinary (Relative RelFun Change DiagramInverses Zigzag)
noncomputable section
universe u v
variable {C D : Relative.{1,0}} {I : Relative.{u,v}}

def blank (I : Relative.{u,v}) : Relative.{u,v} where
  toCategory := I.toCategory
  weak _ := False

def good (A : RelFun (blank I) C) :=
  ∀ {a b} (f : I.Hom a b), I.weak f → forced C (A.map f)

def restore (A : RelFun (blank I) C) (h : good A) : RelFun I (close C) where
  toFun := A.toFun
  weak := h

variable {A B : RelFun (blank I) C}

theorem invariant (t : Change A B) : good A ↔ good B := by
  constructor
  · intro k a b f h
    apply later (contains (t.weak a))
    rw [← t.natural f]
    exact (laws C).compose (k f h) (contains (t.weak b))
  intro k a b f h
  apply (laws C).cancel (f := A.map f) (g := t.val b) (contains (t.weak b))
  exact (congrArg (forced C) (t.natural f)).mpr
    ((laws C).compose (contains (t.weak a)) (k f h))

/-- This also treats backwards steps. The new mark tests propagate
through every intermediate functor, including those chosen only for
the underlying ordinary diagram. -/
theorem restore_zigzag (h : Zigzag A B) :
    (good A ↔ good B) ∧
    ∀ (a : good A) (b : good B), Zigzag (restore A a) (restore B b) := by
  induction h with
  | step t =>
    exact ⟨invariant t,fun _ _ =>
      .step ⟨t.val,fun x => contains (t.weak x),t.natural⟩⟩
  | refl _ => exact ⟨Iff.rfl,fun _ _ => .refl _⟩
  | rev _ k => exact ⟨k.1.symm,fun a b => (k.2 b a).rev⟩
  | join _ _ k l =>
    exact ⟨k.1.trans l.1,fun a b =>
      (k.2 a (k.1.mp a)).join (l.2 (k.1.mp a) b)⟩

end
end WeakUnits.Rezk.Kan.MG.Closure
