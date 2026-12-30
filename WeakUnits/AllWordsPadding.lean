module
public import WeakUnits.StringLiftingPaths

@[expose] public section

/-! # The padding bound for all words including repeated generators -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel Ribbon PathCode Paths Paths.Arms
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x : Tile G} {a b : Sigma G}
noncomputable section
/-- The order isomorphism changes only occurrence names. The homotopy
starts at the map from strings of the original, possibly repeated, word. -/
theorem all_words (x : Tile G) (h : Seamless x) (d : 2 ≤ number (widths E) x) :
    ∃ (K : (paths E).Ends → Type) (t : ∀ w, K w → G w) (y : Tile K)
      (j : StringOf x → StringOf y) (R : Amount K) (f : Subst K (Adjoin K)),
      Names (widths E) x y t ∧ Backwards x y t j ∧
      Plan y R ∧ Insertions R f ∧ Effect y f ∧
      ∃ c : StringOf (f.act y), Steps x (f.act y) ((Weight.all G).count x + 1)
        (fun a => replace f (j a)) (fun _ => c) := by
  obtain ⟨K,t,y,r⟩ := naming (widths E) x
  obtain ⟨j,u⟩ := backwards r
  have s : Seamless y := (Subst.rename t).seamless (by rw [r.1]; exact h)
  have b : 2 ≤ number (widths E) y := r.2.2.2.1.symm ▸ d
  obtain ⟨R,f,p,i,l⟩ := lemma_10_3 y r.2.1 s b
  obtain ⟨c,q⟩ := l.2.2.2.2.2
  rw [r.2.2.1] at q
  exact ⟨K,t,y,j,R,f,r,u,p,i,l,c,q.pre u.1⟩

end
end WeakUnits.Cells.Plane.Tiling
