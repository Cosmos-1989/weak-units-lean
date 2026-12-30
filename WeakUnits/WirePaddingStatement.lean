module
public import WeakUnits.WireSchedule

@[expose] public section

/-! # Occurrence-wise padding in terms of concrete paths and interval labels -/
namespace WeakUnits.Cells.Plane.Tiling.Wires
open Native Band Panel Ribbon PathCode Paths Paths.Arms
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x : Tile G} {a b : Sigma G}
noncomputable section
theorem named (x : Tile G) (s : Simple x) (h : Seamless x)
    (d : 2 ≤ number (widths E) x) :
    ∃ (R : Amount G) (f : Subst G (Adjoin G)), optimal x R ∧ Insertions R f ∧ conclusion x f := by
  simp only [optimal_iff,conclusion_iff]
  exact Tiling.lemma_10_3 x s h d

/-- Starting with the given alphabet, this also supplies the inverse
of erasure on strings and the contraction after transporting along it. -/
theorem lemma_10_3 (x : Tile G) (h : Seamless x) (d : 2 ≤ number (widths E) x) :
    ∃ (K : (paths E).Ends → Type) (t : ∀ w, K w → G w) (y : Tile K)
      (j : StringOf x → StringOf y) (R : Amount K) (f : Subst K (Adjoin K)),
      Names (widths E) x y t ∧ Backwards x y t j ∧
      optimal y R ∧ Insertions R f ∧ conclusion y f ∧
      ∃ c : StringOf (f.act y), Steps x (f.act y) ((Weight.all G).count x + 1)
        (fun a => replace f (j a)) (fun _ => c) := by
  simp only [optimal_iff,conclusion_iff]
  exact all_words x h d

end
end WeakUnits.Cells.Plane.Tiling.Wires
