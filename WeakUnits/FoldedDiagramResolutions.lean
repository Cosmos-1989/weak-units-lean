module
public import WeakUnits.FoldedPathSpans

@[expose] public section

/-! # Relative diagrams of Tamsamani sets and of complete n-fold models over any index -/
namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun Change Zigzag)
open Recursive.Essential (tupleSets)
open Theta.Positive.Rect.Direct (models Resolves grid_spans)
noncomputable section
universe i j
variable {n : Nat} {I : Relative.{i,j}}
theorem detects_zigzag {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    (h : Zigzag (.identity _) (F.follow G)) (A B : RelFun I C) :
    Zigzag A B ↔ Zigzag (A.follow F) (B.follow F) :=
  ⟨fun p => p.post F,fun p => .join (h.pre A) (.join (p.post G) (.rev (h.pre B)))⟩

theorem proposition_resolutions (n : Nat) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ Nonempty (Change (.identity _) (F.follow G)) ∧
      Resolves (G.follow F) (.identity _) ∧ ∀ I : Relative.{i,j},
        (∀ A B : RelFun I (tupleSets.{0} n),
          Zigzag A B ↔ Resolves (A.follow F) (B.follow F)) ∧
        (∀ X Y : RelFun I (models n), Resolves X Y ↔ Zigzag (X.follow G) (Y.follow G)) ∧
        ∀ (A : RelFun I (tupleSets.{0} n)) (X : RelFun I (models n)),
          Resolves (A.follow F) X ↔ Zigzag A (X.follow G) := by
  obtain ⟨F,G,u,v,⟨a⟩,_,_,⟨b⟩,⟨c⟩,⟨d⟩⟩ := proposition_diagrams n
  have s : Zigzag (.identity _) (F.follow G) := .step a
  have t : Zigzag (.identity _) (G.follow F) :=
    .join (.step b) (.join (.rev (.step c)) (.step d))
  refine ⟨F,G,u,v,⟨a⟩,(grid_spans _ _).mp (.rev t),fun J => ⟨?_,?_,?_⟩⟩
  · exact fun A B => (detects_zigzag s A B).trans (grid_spans _ _)
  · exact fun X Y => (grid_spans X Y).symm.trans (detects_zigzag t X Y)
  intro A X
  rw [← grid_spans]
  exact ⟨fun h => .join (s.pre A) (h.post G),fun h => .join (h.post F) (.rev (t.pre X))⟩

end
end WeakUnits.Tamsamani
