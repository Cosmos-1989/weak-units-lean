module
public import WeakUnits.GlobularProductFaces

@[expose] public section

/-! # Products with the source, target and output fibres fixed in advance -/
namespace WeakUnits.StrictTower.Globes.Boundary
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {B B' : (strict 3).Obj} {A A' : (strict 4).Obj}

variable {s : Low B A} {i : Fin 4} {p q r : Ends B}

/-- The prescribed operation on boundaries. For directions 0, 1 and 2
both faces are multiplied. For direction 3 the adjacent faces agree
and only the two outside faces remain. -/
def Rule (s : Low B A) (i : Fin 4) (p q r : Ends B) : Prop :=
  if i.val = 3 then
    p.cell true = q.cell false ∧ r.cell false = p.cell false ∧ r.cell true = q.cell true
  else ∀ e, productAt 4 3 i.val A (include₃ s (p.cell e)) (include₃ s (q.cell e))
    (include₃ s (r.cell e))

theorem include_inj (s : Low B A) : Function.Injective (include₃ s) :=
  Function.LeftInverse.injective (project_include s)

theorem rule_of_product {x : Between s p} {y : Between s q} {z : Between s r}
    (h : productAt 4 4 i.val A x.val y.val z.val) : Rule s i p q r := by
  unfold Rule
  split
  next t =>
    rw [t] at h
    have eq := (fits (Nat.le_refl 4) (Nat.lt_succ_self 3)).mp ⟨_,h⟩
    rw [top_end,top_end,x.property,y.property] at eq
    refine ⟨include_inj s eq,include_inj s ?_,include_inj s ?_⟩
    · rw [← z.property,← x.property]
      exact external_faces false (Nat.le_refl 4) h
    rw [← z.property,← y.property]
    exact external_faces true (Nat.le_refl 4) h
  next t =>
    intro e
    rw [← x.property,← y.property,← z.property]
    exact lateral (Nat.le_refl 4) (by omega) h e

namespace Rule
variable (h : Rule s i p q r)
include h

theorem composable (x : Between s p) (y : Between s q) :
    ∃ z : Between s r, productAt 4 4 i.val A x.val y.val z.val := by
  unfold Rule at h
  split at h
  next t =>
    rw [t]
    obtain ⟨c,m⟩ := axis₃_exists (T := A) (x := x.val) (y := y.val)
      (by rw [x.property,y.property,h.1])
    refine ⟨⟨c,?_⟩,m⟩
    intro e
    rw [external_faces e (Nat.le_refl 4) m]
    cases e
    · exact (x.property false).trans (congrArg (include₃ s) h.2.1.symm)
    exact (y.property true).trans (congrArg (include₃ s) h.2.2.symm)
  next t =>
    have j : i.val < 3 := by omega
    have k := (fits (by decide : 3 ≤ 4) j).mp ⟨_,h false⟩
    rw [← x.property,← y.property,end_side,end_side] at k
    obtain ⟨c,m⟩ := (fits (Nat.le_refl 4) i.isLt).mpr k
    refine ⟨⟨c,?_⟩,m⟩
    intro e
    have u := lateral (Nat.le_refl 4) j m e
    rw [x.property,y.property] at u
    exact (coherent (by decide : 3 ≤ 4) j).unique u (h e)

def mul (x : Between s p) (y : Between s q) : Between s r := (h.composable x y).choose

theorem graph (x : Between s p) (y : Between s q) :
    productAt 4 4 i.val A x.val y.val (h.mul x y).val := (h.composable x y).choose_spec

theorem unique (x : Between s p) (y : Between s q) (z : Between s r) :
    productAt 4 4 i.val A x.val y.val z.val ↔ h.mul x y = z := by
  refine ⟨fun e => Subtype.ext ((coherent (Nat.le_refl 4) i.isLt).unique (h.graph x y) e),?_⟩
  rintro rfl
  exact h.graph x y

end Rule

end
end WeakUnits.StrictTower.Globes.Boundary
