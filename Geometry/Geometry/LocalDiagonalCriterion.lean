module
public import Geometry.LocalDiagonalTest

@[expose] public section

/-! # One diagonal and two literal paths detect the full enriched equivalence -/
namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory
noncomputable section
variable {I : Theta.Cat} {A B U V : Full I} (P : Presented I)
variable (f : A ⟶ B) (u : A ⟶ U) (v : B ⟶ V) (k : U ⟶ V)

/-- No fibrancy or locality is required of either original endpoint.
All paths here are interval maps in the presheaf category. -/
theorem diagonal_criterion (hu : P.tested u) (hv : P.tested v)
    (hU : P.models U) (hV : P.models V) (s : SinglePath (f ≫ v) (u ≫ k)) :
    (P.tested f ↔ TwoTests f U V) ∧
    (P.tested f ↔ ∃ d : B ⟶ U, SinglePath (f ≫ d) u ∧ SinglePath (d ≫ k) v) := by
  have a : P.tested f → TwoTests f U V :=
    fun h => ⟨(P.tested_components_bijective f h hU).2,(P.tested_components_bijective f h hV).1⟩
  have b := make_diagonal f u v k s (P.agrees.fibrant hU) (P.agrees.fibrant hV)
  have c : (∃ d : B ⟶ U, SinglePath (f ≫ d) u ∧ SinglePath (d ≫ k) v) → P.tested f := by
    rintro ⟨d,l,r⟩
    apply (P.test_iff _).mpr
    exact diagonal_iso P.reflectHo ((project I).map f) ((project I).map u)
      ((project I).map v) ((project I).map k) ((project I).map d)
      ((P.test_iff u).mp hu) ((P.test_iff v).mp hv) s.same_component
      l.same_component r.same_component
  exact ⟨⟨a, c ∘ b⟩,⟨b ∘ a,c⟩⟩

end
end WeakUnits.Geometry.Sites.Presented
