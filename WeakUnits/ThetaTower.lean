module
public import WeakUnits.AllFaces
public import WeakUnits.ThetaGenerators

@[expose] public section

/-! # A presentation of the whole tower of Θ sites

The coordinate laws determine the morphisms, identity, composition,
active and inert operators and globes. The comparison statement uses
only these laws, independently of the implementation of composition
by choice of an intermediate slot.
-/
namespace WeakUnits.Theta
open Pasting Collapse

/-- Coordinates on the wreath product of the simplex category with C. -/
structure Coordinates {C D : Cat} (S : Support C) (R : Support D) where
  form : Shape C → D.Obj
  bij : Function.Injective form
  all : ∀ d, ∃ x, form x = d
  read : ∀ {x y}, D.hom (form x) (form y) → Hom x y
  one : ∀ x y, Function.Injective (@read x y)
  onto : ∀ {x y} (f : Hom x y), ∃ a, read a = f
  id₁ : ∀ x, (read (D.unit (form x))).outer = Arrow.ident x.len
  id₂ : ∀ x i h, (read (D.unit (form x))).inner i i h = C.unit _
  mul₁ : ∀ {x y z} (a : D.hom (form x) (form y)) (b : D.hom (form y) (form z)),
    (read (D.mul a b)).outer = (read a).outer.comp (read b).outer
  mul₂ : ∀ {x y z} (a : D.hom (form x) (form y)) (b : D.hom (form y) (form z))
    i j k h t u, (read (D.mul a b)).inner i k u = C.mul ((read a).inner i j h) ((read b).inner j k t)
  active : ∀ {x y} (f : D.hom (form x) (form y)), R.active f ↔ Support.Wreath.Active S (read f)
  inert : ∀ {x y} (f : D.hom (form x) (form y)), R.inert f ↔ Support.Wreath.Inert S (read f)
  globe : ∀ x, R.globe (form x) ↔ Support.Wreath.Globe S x

noncomputable def coordinates (n : Nat) :
    Coordinates (Support.thetaSystem n) (Support.thetaSystem (n+1)) where
  form := id
  bij := fun _ _ e => e
  all d := ⟨d,rfl⟩
  read := id
  one _ _ := fun _ _ e => e
  onto f := ⟨f,rfl⟩
  id₁ _ := rfl
  id₂ _ _ _ := rfl
  mul₁ _ _ := rfl
  mul₂ := component
  active _ := Iff.rfl
  inert _ := Iff.rfl
  globe _ := Iff.rfl

noncomputable def disk : (n : Nat) → Nat → (theta n).Obj
  | 0, _ => ()
  | n+1, 0 => (theta (n+1)).pt
  | n+1, j+1 => ⟨1,fun _ => disk n j⟩

theorem disk_top (n : Nat) : disk n n = (topGlobe n).obj := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun d : (theta n).Obj => (⟨1,fun _ => d⟩ : Shape (theta n))) ih

theorem disk_inc {j n : Nat} (h : j ≤ n) : (Reduction.top n).i.obj (disk n j) = disk (n+1) j := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rfl
  | succ n ih =>
    cases j with
    | zero =>
      apply congrArg (Shape.mk (C := theta (n+1)) 0)
      exact funext fun i => Fin.elim0 i
    | succ j =>
      exact congrArg (fun d : (theta (n+1)).Obj => (⟨1,fun _ => d⟩ : Shape (theta (n+1))))
        (ih (Nat.le_of_succ_le_succ h))

theorem disk_globe (n j : Nat) : (Support.thetaSystem n).globe (disk n j) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    cases j
    · exact ⟨Nat.zero_le _,fun i => Fin.elim0 i⟩
    exact ⟨Nat.le_refl _,fun _ => ih _⟩

theorem disk_faces (n j : Nat) (h : j < n) :
    Nonempty (GlobeFaces (Support.thetaSystem n) (disk n j) (disk n (j+1))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [← disk_inc (Nat.le_of_lt_succ h)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|k
    · rw [disk_top,disk_top]
      exact ⟨GlobeFaces.highest j⟩
    rw [← disk_inc k]
    obtain ⟨d⟩ := ih k
    exact ⟨d.raise⟩

end WeakUnits.Theta
