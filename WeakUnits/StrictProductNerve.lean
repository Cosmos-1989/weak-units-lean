module
public import WeakUnits.GlobularDiagrams
public import WeakUnits.StrictRealizedDiagrams

@[expose] public section

/-! # The nerve detects and reflects every same-dimensional multiplication -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {n k i : Nat} {K L : SetPre (theta n)}

variable {A : (strict n).Obj} {a b c : (cells n k).obj A}

theorem joins_of_product (u : productAt n k i A a b c) :
    Joins n k i (N (n := n) A) ((globular n k).name a)
      ((globular n k).name b) ((globular n k).name c) := by
  induction n generalizing k i with
  | zero => exact False.elim u
  | succ n ih =>
    cases k with
    | zero => exact False.elim u
    | succ k =>
      cases i with
      | zero =>
        change Across (pairs n k) A a b c at u
        obtain ⟨l,r,w,f,g,rfl,rfl,rfl⟩ := u
        exact (globular n k).triangle (A := A) (a := l) (b := r) (c := w) (pairs n k) f g
      | succ i =>
        change Within (cells n k) (productAt n k i) A a b c at u
        obtain ⟨l,r,f,g,v,rfl,rfl,rfl,m⟩ := u
        exact (ih m).map (Reading.suspendAt (description n) A l r)

theorem product_iff_joins (s : k ≤ n) (h : i < k) :
    productAt n k i A a b c ↔ Joins n k i (N (n := n) A)
      ((globular n k).name a) ((globular n k).name b) ((globular n k).name c) := by
  refine ⟨joins_of_product,?_⟩
  intro u
  have m := congrArg (globular n i).read (u.meet h)
  erw [read_endpoint,read_endpoint,Reading.read_name,Reading.read_name] at m
  obtain ⟨d,g⟩ := (fits s h).mpr m
  have e := congrArg (globular n k).read
    ((joins_of_product g).unique u ((density n).strict A))
  rw [Reading.read_name,Reading.read_name] at e
  exact e ▸ g

theorem read_product (s : k ≤ n) (h : i < k)
    {a b c : (N (n := n) A).obj (disk n k)} :
    productAt n k i A ((globular n k).read a) ((globular n k).read b) ((globular n k).read c) ↔
      Joins n k i (N (n := n) A) a b c := by
  erw [product_iff_joins s h,Reading.name_read,Reading.name_read,Reading.name_read]

namespace Boundary.Realized
variable (X : Realized K)

theorem eval_product (s : k ≤ n) (h : i < k) {a b c : K.obj (disk n k)} :
    productAt n k i X.obj (X.eval k a) (X.eval k b) (X.eval k c) ↔ Joins n k i K a b c := by
  refine (read_product s h).trans ?_
  refine ⟨fun u => ?_,fun u => u.map X.iso.to⟩
  have e := u.map X.iso.inv
  rwa [X.iso.left,X.iso.left,X.iso.left] at e

end Boundary.Realized

end
end WeakUnits.StrictTower.Globes
