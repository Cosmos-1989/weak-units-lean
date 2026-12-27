module
public import Geometry.SpecialHorn

@[expose] public section

/-! # Special outer horn lifting for Mathlib simplicial sets -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

theorem liftSpecial [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (f : (Λ[n+2,0] : SSet) ⟶ X) (g : Δ[n+2] ⟶ Y)
    (w : CommSq f Λ[n+2,0].ι p g) (k : Leading (read f)) :
    w.HasLift := by
  obtain ⟨z,e,t⟩ := special _ (read_ok f) k _ ((face_square f g p).mp w.w)
  refine ⟨⟨yonedaEquiv.symm z, (faces_eq f _).mpr ?_,?_⟩⟩
  · rwa [Equiv.apply_symm_apply]
  rw [yonedaEquiv_symm_comp,e,Equiv.symm_apply_apply]

theorem terminal_quasi : Quasicategory (⊤_ SSet.{u}) :=
  (quasicategory_iff_innerFibration _).mpr ⟨by
    intro A B i h
    have : IsIso (terminal.from (⊤_ SSet.{u})) := by
      rw [Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
      infer_instance
    infer_instance⟩

theorem fillSpecial [X.Quasicategory] (f : (Λ[n+2,0] : SSet) ⟶ X)
    (k : Leading (read f)) : ∃ g : Δ[n+2] ⟶ X, Λ[n+2,0].ι ≫ g = f := by
  let w : CommSq f Λ[n+2,0].ι (terminal.from X) (terminal.from _) :=
    ⟨Subsingleton.elim ..⟩
  let _ := terminal_quasi.{u}
  let _ := liftSpecial _ _ w k
  exact ⟨w.lift,w.fac_left⟩

theorem fillLeading [X.Quasicategory] (a : Faces X (0 : Fin (n+3))) (h : Compatible a)
    (k : Leading a) : ∃ z : X _⦋n+2⦌, ∀ j hj, X.δ j z = a j hj := by
  obtain ⟨f,rfl⟩ := write h
  obtain ⟨g,u⟩ := fillSpecial f k
  exact ⟨yonedaEquiv g,(faces_eq f _).mp u⟩

end
end WeakUnits.Geometry.Joyal
