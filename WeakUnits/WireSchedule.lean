module
public import WeakUnits.WireMinimum

@[expose] public section

/-! # The port rule and the same substitution in both conclusions -/
namespace WeakUnits.Cells.Plane.Tiling.Wires
open Native Band Panel Ribbon PathCode Paths Paths.Arms
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x : Tile G} {a b : Sigma G}
noncomputable section
open scoped Classical

def schedule (v : Lists G) (a b : Sigma G) (M : Nat) : Amount G where
  inlet c := if onArm v a b c ∨ c = a then 0 else if ∃ l, v (c :: l) then 2*M else M
  outlet c := if onArm v a b c ∨ c = b then 0 else if ∃ l, v (l ++ [c]) then 2*M else M

def optimal (x : Tile G) (R : Amount G) :=
  let v := routes (widths E) x
  ∃ a b, admissible (widths E) x v a b ∧ precedes v a b ∧
    minimum (widths E) x (cost x v a b) ∧
    R = schedule v a b ((Weight.all G).count x + 2)

def conclusion (x : Tile G) (f : Subst G (Adjoin G)) :=
  Simple (f.act x) ∧ Seamless (f.act x) ∧
  number (widths E) (f.act x) = number (widths E) x ∧
  (∀ n, minimum (widths E) (f.act x) n ↔ minimum (widths E) x n) ∧
  (∀ q, Subword q (f.act x) → q ≠ f.act x → decrease (widths E) x q) ∧
  ∃ c : StringOf (f.act x),
    Steps x (f.act x) ((Weight.all G).count x + 1) (replace f) (fun _ => c)

theorem optimal_iff {R : Amount G} : optimal x R ↔ Plan x R := by
  simp only [optimal,exact_routes,admissible_iff,minimum_eq]
  rfl

theorem conclusion_iff {f : Subst G (Adjoin G)} : conclusion x f ↔ Effect x f := by
  simp only [conclusion,minimum_eq,decrease_iff,Effect]

end
end WeakUnits.Cells.Plane.Tiling.Wires
