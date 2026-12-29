module
public import Geometry.FibreTransport

@[expose] public section

/-! # Pullback along the ends of any weakly constant parameter -/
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

theorem endpoint (r : T ⟶ D) (e : r ≫ d = a)
    (m : Mono r) (u : pointwise I r) :
    letI := Recognition.model (fibrantDiagrams I)
    Fibration p → Mono (compare i w z r e) ∧ pointwise I (compare i w z r e) := by
  let := Recognition.model (fibrantDiagrams I)
  intro k
  have q := FibrantBaseChange.square i w z r e
  exact ⟨MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _) q.flip m,
    Evaluation.along q.flip (fibrantDiagrams I) (along l z k) u⟩

include v in
theorem fibrant (h : Fibrant T) :
    letI := Recognition.model (fibrantDiagrams I)
    Fibration p → (fibrantDiagrams I).models Y := by
  let := Recognition.model (fibrantDiagrams I)
  intro k
  have t := (Recognition.fibrant (fibrantDiagrams I) _).mpr h
  have l := along j v k
  intro G H u
  exact (Recognition.fibrant (fibrantDiagrams I) _).mp (isFibrant_of_fibration g) u

include w v z in
theorem cross (r t : T ⟶ D) (e : r ≫ d = a) (e' : t ≫ d = b)
    (m : Mono r) (n : Mono t) (u : pointwise I r) (u' : pointwise I t)
    (h : Fibrant T) : letI := Recognition.model (fibrantDiagrams I)
    Fibration p → ∃ q : X ⟶ Y, pointwise I q ∧ (∃ e, Inverse q e) ∧
      (Fibrant E → component (q ≫ j) = component i) := by
  let := Recognition.model (fibrantDiagrams I)
  intro k
  obtain ⟨_,h₁⟩ := endpoint w z r e m u k
  obtain ⟨l₂,h₂⟩ := endpoint v z t e' n u' k
  have y : (fibrantDiagrams I).models Y := fibrant v h k
  obtain ⟨β,_,c,o⟩ := across h₁ h₂ l₂ y
  refine ⟨_,c,(pointwise_iff_inverse (fibrant w h k) y _).mp c,fun he => ?_⟩
  have eq := o he l
  rw [first,first] at eq
  exact eq

end
end WeakUnits.Geometry.Sites.Transport
