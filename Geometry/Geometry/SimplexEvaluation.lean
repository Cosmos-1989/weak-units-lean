module
public import Geometry.VerticalBoundary

@[expose] public section

/-! # A representing object for parametrized simplices with prescribed vertices -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings push Detected detect_string)

open Large (encode decode simplex delta)
variable {P Q : SSet.{1}} {x : Vertices X m}

def evaluateSimplex (x : Vertices X m) : Δ[m] ⊗ Maps x ⟶ X where
  app j := ↾fun z => (z.2.val : Grid X m j.unop.len).app (decode z.1) (Delta.ident _)
  naturality p q d := by
    apply ConcreteCategory.hom_ext
    intro z
    have e := (z.2.val : Grid X m p.unop.len).nat (delta d.unop) (decode z.1) (Delta.ident _)
    unfold cut at e
    rw [Large.simplex_delta] at e
    exact e.symm

theorem evaluate_fixed (x : Vertices X m) : Fixed x (evaluateSimplex x) := by
  intro i
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  exact congrArg (fun t : Grid X 0 j.unop.len => t.app (Delta.drop _) (Delta.ident _))
    (z.property i)

theorem evaluate_classifying {f : Δ[m] ⊗ P ⟶ X} (h : Fixed x f) :
    Δ[m] ◁ classifying h ≫ evaluateSimplex x = f := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  change f.app j (encode (decode z.1),cut P (Delta.ident _) z.2) = f.app j z
  rw [Large.encode_decode,cut_id]
  rfl

theorem classifying_evaluate (p : P ⟶ Maps x) :
    classifying ((evaluate_fixed x).pre p) = p := by
  apply SSet.hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  apply Grid.ext
  intro k a b
  have w := ConcreteCategory.congr_hom (p.naturality (simplex b).op) z
  exact congrArg (fun t : (Maps x) _⦋k⦌ =>
    (t.val : Grid X m k).app a (Delta.ident k)) w

def classified (P : SSet.{1}) (x : Vertices X m) :
    (P ⟶ Maps x) ≃ {f : Δ[m] ⊗ P ⟶ X // Fixed x f} where
  toFun p := ⟨_,(evaluate_fixed x).pre p⟩
  invFun f := classifying f.property
  left_inv := classifying_evaluate
  right_inv f := Subtype.ext (evaluate_classifying f.property)

theorem classifying_pre {f : Δ[m] ⊗ P ⟶ X} (h : Fixed x f) (u : Q ⟶ P) :
    classifying (h.pre u) = u ≫ classifying h := by
  apply (classified Q x).injective
  apply Subtype.ext
  change Δ[m] ◁ classifying _ ≫ _ = Δ[m] ◁ (u ≫ classifying h) ≫ _
  rw [evaluate_classifying,MonoidalCategory.whiskerLeft_comp,Category.assoc,evaluate_classifying]

end
end WeakUnits.Geometry.Rectangular
