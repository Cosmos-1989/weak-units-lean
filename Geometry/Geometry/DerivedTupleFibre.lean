module
public import Geometry.FibrantTuples
public import Geometry.PullbackLeg

@[expose] public section

/-! # The strict tuple fibre agrees with the pullback for any fibrant replacement of the tuple -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open WeakUnits.Geometry.Sites.Recognition (model acyclic)
open Presented (fibrantDiagrams)
variable {I : Theta.Cat} {A B : Full I} (Y : Full (delta I)) {m : ℕ}

variable (z : Tuple.Points (read Y) m)
open WeakUnits.Geometry.FibrantBaseChange (replace compare first second)
variable {X P : Full I}

theorem derived (h : Fibrant Y)
    {a : P ⟶ row Y m} {b : P ⟶ X} {p : X ⟶ vertices Y m}
    (v : IsPullback a b (evaluate Y m) p)
    (j : ⊤_ (Full I) ⟶ X) (e : j ≫ p = tuplePoint Y z) :
    letI := model (fibrantDiagrams I)
    WeakEquivalence j → Fibration p →
      ∃ u : fibre Y z ⟶ P, u ≫ a = includeFibre Y z ∧
        u ≫ b = terminal.from _ ≫ j ∧ pointwise I u ∧ ∃ s, Inverse u s := by
  let := model (fibrantDiagrams I)
  intro l k
  have f := (input Y m h).2.2
  have t := (input Y m h).2.1
  have d : IsFibrant (⊤_ (Full I)) := by
    change Fibration (terminal.from (⊤_ (Full I)))
    rw [show terminal.from (⊤_ (Full I)) = 𝟙 _ by subsingleton]
    infer_instance
  have q : IsFibrant P := by
    have : IsFibrant X := isFibrant_of_fibration p
    have := FibrantBaseChange.along a v f
    exact isFibrant_of_fibration b
  have g := FibrantBaseChange.replace _ (strict Y z) v j e
    (fun i m => (Recognition.left _ i).mpr m) f l d t k
  have r := (Recognition.fibrant (fibrantDiagrams I) _).mpr (fixed_fibrant Y z h)
  have w := (Recognition.on_fibrants (fibrantDiagrams I) _ r q).mp g
  refine ⟨FibrantBaseChange.compare _ (strict Y z) v j e,
    FibrantBaseChange.first _ _ _ _ _,FibrantBaseChange.second _ _ _ _ _,w,?_⟩
  exact (pointwise_iff_inverse (fixed_fibrant Y z h)
    ((Recognition.fibrant (fibrantDiagrams I) _).mp q) _).mp w

end
end WeakUnits.Geometry.Sites.InnerTuples
