module
public import Geometry.PathPullback
public import WeakUnits.ObjectPairCoverage
public import WeakUnits.KanMappingSpaces

@[expose] public section

/-! # Equivalent fibres over any two maps in the same component of the mapping space -/
namespace WeakUnits.Geometry.Sites.Transport
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Presented (fibrantDiagrams)
noncomputable section
variable {I : Theta.Cat} {A B C D E T : Full I}
open FibrantBaseChange (compare first second square along)
variable {X Y Z : Full I} {p : E ⟶ B}
  {i : X ⟶ E} {f : X ⟶ T} {a : T ⟶ B} (w : IsPullback i f p a)
  {j : Y ⟶ E} {g : Y ⟶ T} {b : T ⟶ B} (v : IsPullback j g p b)
  {l : Z ⟶ E} {s : Z ⟶ D} {d : D ⟶ B} (z : IsPullback l s p d)

theorem at_time (T : Full I) (n : Fin 2) :
    Mono (Vertical.endpoint T n) ∧ pointwise I (Vertical.endpoint T n) := by
  let := Recognition.model (fibrantDiagrams I)
  have h := weak.mpr (Vertical.inverse T).pointwise
  exact ⟨(mono_iff _).mpr (fun _ _ _ _ e => congrArg Prod.fst e),
    weak.mp (weakEquivalence_of_postcomp_of_fac (Vertical.round T n))⟩

theorem path (k : Fibrant B) (e : component a = component b) :
    ∃ d : Vertical.cylinder T ⟶ B, Vertical.endpoint T 0 ≫ d = a ∧
      Vertical.endpoint T 1 ≫ d = b := by
  have h : Pasting.KanObject ((read T).maps (read B)) :=
    Theta.Positive.Entire.mapping_kan (read T) ((fibrant_iff B).mp k)
  obtain ⟨q,e₀,e₁⟩ := Theta.Indexed.Stage₀.connected h (same.mp e)
  refine ⟨maps _ _ q,read_injective ?_,read_injective ?_⟩
  · exact congrArg Theta.Transform.forget e₀
  exact congrArg Theta.Transform.forget e₁

include w v in
theorem same_base (k : Fibrant B) (h : Fibrant T) (e : component a = component b) :
    letI := Recognition.model (fibrantDiagrams I)
    Fibration p → ∃ q : X ⟶ Y, pointwise I q ∧ (∃ r, Inverse q r) ∧
      component (q ≫ j) = component i := by
  let := Recognition.model (fibrantDiagrams I)
  intro hp
  obtain ⟨d,h₀,h₁⟩ := path k e
  obtain ⟨q,c,u,s⟩ := cross w v (IsPullback.of_hasPullback p d)
    _ _ h₀ h₁ (at_time T 0).1 (at_time T 1).1 (at_time T 0).2 (at_time T 1).2 h hp
  have hb := (Recognition.fibrant (fibrantDiagrams I) B).mpr k
  refine ⟨q,c,u,s ?_⟩
  intro G H a
  exact (Recognition.fibrant (fibrantDiagrams I) E).mp (isFibrant_of_fibration p) a

end
end WeakUnits.Geometry.Sites.Transport
