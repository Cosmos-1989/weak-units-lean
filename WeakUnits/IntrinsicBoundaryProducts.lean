module
public import WeakUnits.GlobularBinaryShapes
public import WeakUnits.FixedBoundaryEquations

@[expose] public section

/-! # The whole multiplication rule is determined in the prescribed three-category -/
namespace WeakUnits.StrictTower.Globes.Boundary
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {B B' : (strict 3).Obj} {A A' : (strict 4).Obj}

variable {i : Fin 4} {p q r : Ends B}

theorem include_product (s : Low B A) {j : Nat} (h : j < 3) {x y z : TopCells 3 B} :
    productAt 4 3 j A (include₃ s x) (include₃ s y) (include₃ s z) ↔ productAt 3 3 j B x y z := by
  refine (read_product (by decide : 3 ≤ 4) h).trans ?_
  refine (joins_lower h).symm.trans ?_
  refine Iff.trans ?_ (product_iff_joins (Nat.le_refl 3) h).symm
  refine ⟨fun u => ?_,fun u => u.map s.to⟩
  have w := u.map s.inv
  erw [s.left,s.left,s.left] at w
  exact w

/-- All data are internal to B. The choice of the four-category and
the identification of its skeleton have disappeared. -/
def Ends.Product (i : Fin 4) (p q r : Ends B) : Prop :=
  if i.val = 3 then
    p.cell true = q.cell false ∧ r.cell false = p.cell false ∧ r.cell true = q.cell true
  else ∀ e, productAt 3 3 i.val B (p.cell e) (q.cell e) (r.cell e)

theorem rule_iff (s : Low B A) : Rule s i p q r ↔ Ends.Product i p q r := by
  unfold Rule Ends.Product
  split
  · exact Iff.rfl
  next e => exact forall_congr' fun _ => include_product s (by omega)

theorem Ends.Product.image (g : (strict 3).Hom B B') (h : Ends.Product i p q r) :
    Ends.Product i (p.map g) (q.map g) (r.map g) := by
  unfold Ends.Product at *
  split at h <;> rename_i e
  · rw [ite_eq_left e]
    exact ⟨congrArg ((cells 3 3).map g) h.1,congrArg ((cells 3 3).map g) h.2.1,
      congrArg ((cells 3 3).map g) h.2.2⟩
  rw [ite_eq_right e]
  exact fun t => product_map (Nat.le_refl 3) (show i.val < 3 by omega) g (h t)

theorem Ends.Product.unique {r' : Ends B} (h : Ends.Product i p q r) (h' : Ends.Product i p q r') :
    r = r' := by
  unfold Ends.Product at *
  split at h <;> rename_i e
  · rw [ite_eq_left e] at h'
    apply Ends.ext
    intro b
    cases b
    · exact h.2.1.trans h'.2.1.symm
    exact h.2.2.trans h'.2.2.symm
  rw [ite_eq_right e] at h'
  exact Ends.ext fun b => (coherent (Nat.le_refl 3) (show i.val < 3 by omega)).unique (h b) (h' b)

end
end WeakUnits.StrictTower.Globes.Boundary
