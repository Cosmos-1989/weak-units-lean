module
public import WeakUnits.ChainSegments

@[expose] public section

/-! # Small full subcategories of a large nerve -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative)
open Tamsamani Transfer
open Classical
noncomputable section
variable {A : Relative.{1,0}} {I : Type} {U : I → A.Obj} {m k l : Nat}

/-- A horizontal chain with its vertices indexed by a small type. -/
structure Labelled (A : Relative.{1,0}) {I : Type} (U : I → A.Obj) (m : Nat) where
  point : Fin (m+1) → I
  arrow : ∀ {i j}, i ≤ j → A.Hom (U (point i)) (U (point j))
  unit : ∀ i, arrow (Fin.le_refl i) = A.one (U (point i))
  law : ∀ {i j k} (h : i ≤ j) (l : j ≤ k),
    A.mul (arrow h) (arrow l) = arrow (Fin.le_trans h l)

namespace Labelled
def forget (x : Labelled A U m) : Chain A m :=
  ⟨U ∘ x.point,x.arrow,x.unit,x.law⟩

theorem ext {x y : Labelled A U m} (p : x.point = y.point)
    (e : ∀ {i j} (h : i ≤ j), HEq (x.arrow h) (y.arrow h)) : x = y := by
  cases x
  cases y
  dsimp at p e
  subst_vars
  cases funext fun i => funext fun j => funext fun h => eq_of_heq (e (i := i) (j := j) h)
  rfl

theorem injective (d : Function.Injective U) :
    Function.Injective (forget (A := A) (U := U) (m := m)) := by
  intro x y e
  have q {a b : Chain A m} (h : a = b) {i j} (l : i ≤ j) : HEq (a.arrow l) (b.arrow l) :=
    by cases h; rfl
  exact ext (funext fun i => d (congrArg (fun t => t.point i) e)) (fun h => q e h)

theorem exists_iff (x : Chain A m) :
    (∃ y : Labelled A U m, y.forget = x) ↔ ∀ i, ∃ t, U t = x.point i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨y.point i,rfl⟩
  intro h
  let p := fun i => (h i).choose
  have e : U ∘ p = x.point := funext fun i => (h i).choose_spec
  generalize p = v at e
  cases x
  dsimp only at e
  subst_vars
  exact ⟨⟨v,by assumption,by assumption,by assumption⟩,rfl⟩

end Labelled

end
end WeakUnits.Rezk.Kan.MG
