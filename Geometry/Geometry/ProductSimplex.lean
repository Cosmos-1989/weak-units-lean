module
public import Geometry.FullDiagrams
public import WeakUnits.RectangularIndex
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.IsoCat

@[expose] public section

/-! # The recursive product index is isomorphic to the finite product of simplex categories -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

abbrev Grid (n : ℕ) := Fin n → SimplexCategory
abbrev Index (n : ℕ) := Sites.Shape (product n)

def tuple (n : ℕ) : Index n → Grid n :=
  match n with
  | 0 => fun _ => Fin.elim0
  | n+1 => fun p => Fin.cases ⦋p.1⦌ (tuple n p.2)

theorem tuple_one : Function.Injective (tuple n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | succ n ih =>
    intro a b e
    exact Prod.ext (congrArg (fun t : Grid (n+1) => (t 0).len) e)
      (ih (funext fun i : Fin n => congrFun e i.succ))

theorem tuple_onto : Function.Surjective (tuple n) := by
  induction n with
  | zero => exact fun _ => ⟨(),funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro p
    obtain ⟨x,e⟩ := ih (fun i => p i.succ)
    exact ⟨((p 0).len,x),by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact congrFun e j⟩

def operators (n : ℕ) {p q : Index n} (f : p ⟶ q) : tuple n p ⟶ tuple n q :=
  match n, p, q, f with
  | 0, _, _, _ => fun i => Fin.elim0 i
  | n+1, p, q, f => fun i =>
    Fin.cases (motive := fun j => tuple (n+1) p j ⟶ tuple (n+1) q j)
      (simplexHom f.1) (fun j => operators n f.2 j) i

theorem operator_one {p q : Index n} :
    Function.Injective (operators n (p := p) (q := q)) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | succ n ih =>
    intro f g e
    have h : simplexHom f.1 = simplexHom g.1 := congrFun e 0
    exact Prod.ext ((operator_simplexHom _).symm.trans
      ((congrArg operator h).trans (operator_simplexHom _))) (ih (funext fun i : Fin n => congrFun e i.succ))

theorem operator_onto {p q : Index n} :
    Function.Surjective (operators n (p := p) (q := q)) := by
  induction n with
  | zero => exact fun _ => ⟨(),funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro f
    obtain ⟨g,e⟩ := ih (p := p.2) (q := q.2) (fun j => f j.succ)
    refine ⟨(operator (f 0),g),?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact simplexHom_operator (f 0)
    | succ j => exact congrFun e j

def index (n : ℕ) : Index n ⥤ Grid n where
  obj := tuple n
  map := operators n
  map_id p := by
    induction n with
    | zero => exact funext fun i => Fin.elim0 i
    | succ n ih =>
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact congrFun (ih p.2) j
  map_comp {p q r} f g := by
    induction n with
    | zero => exact funext fun i => Fin.elim0 i
    | succ n ih =>
      funext i
      cases i using Fin.cases with
      | zero => exact simplexHom_comp f.1 g.1
      | succ j => exact congrFun (ih f.2 g.2) j

instance (n : ℕ) : (index n).IsIso where
  bijective_obj := ⟨tuple_one,tuple_onto⟩
  faithful := ⟨fun {_ _} => operator_one⟩
  full := ⟨fun {_ _} => operator_onto⟩

end
end WeakUnits.Geometry.Multi
