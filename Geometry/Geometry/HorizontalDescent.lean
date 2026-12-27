module
public import Geometry.SheetsAndHomotopies
public import Geometry.ParametrizedEquivalences

@[expose] public section

/-! # Fullness and reflection of homotopies on the horizontal row -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

open Rezk.Kan.Embedding (diagonal along front includeRow place sample takeRow flatten sheet spread)
open Bisimplicial.Ho (horizontal horizontalMap)
open SimplicialHo (interval atBit Related Inverses Categorical Pair)
variable {A B C : Space.{1} 1} {X Y Z : SSet.{1}} {K L : Space.{1} 0}


open Rezk.Kan.Embedding (tilt turn)
open MG (Comparison Weak)

open Bisimplicial.Underlying (underlying)
open SimplicialHo (Same)

def viaDiagonal (c : Comparison B) (f : Hom A B) : diag A ⟶ horizontal B :=
  (wrap A).inv ≫ visible (turn c f)

theorem via_bottom (c : Comparison B) (f : Hom A B) :
    embed A ≫ viaDiagonal c f = horizontalMap f := by
  exact visible_turn c f

theorem homotopic_iff (a : Fibrant A) (b : CSS.Complete B) {f g : Hom A B} :
    Homotopic f g ↔ Related (horizontalMap f) (horizontalMap g) := by
  refine ⟨fun e => related_row e b.fibrant,?_⟩
  intro h
  let _ := underlying b
  let c := MG.comparison b.fibrant (MG.intervals b)
  have r : Related (viaDiagonal c f) (viaDiagonal c g) :=
    ((categorical a).reflects (by rw [via_bottom,via_bottom]; exact h.same)).related
  have t := Joyal.related_pre r (wrap A).hom
  rw [viaDiagonal,viaDiagonal,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc] at t
  exact Embedding.turn_injective c ((visible_iff b).mpr t)

theorem diagonal_descent (b : CSS.Complete B) (p : diag A ⟶ horizontal B) (u : Respects p) :
    ∃ f : Hom A B, Related (horizontalMap f) (embed A ≫ p) := by
  let c := MG.comparison b.fibrant (MG.intervals b)
  obtain ⟨g,e⟩ := visible_surjective ((wrap A).hom ≫ p)
  have w (z : A.pt (0,()) 1) :
      Weak B (g.app (p := (1,())) (k := 0) (Embedding.raised (A := A) z)) := by
    have q : IsoEdge (X := horizontal B) ((visible g).app (op ⦋1⦌) (Embedding.raised (A := A) z)) := by
      rw [e]
      exact u z
    exact (Bisimplicial.Underlying.weak_iff b (Joyal.edgeOf (X := horizontal B) _)).mpr q
  obtain ⟨f,t⟩ := Embedding.turn_surjective c g w
  have h := Joyal.related_pre ((visible_iff b).mp t) (Large.induced (includeRow A))
  rw [visible_turn,e,← Category.assoc] at h
  exact ⟨f,h⟩

theorem horizontal_full (a : Fibrant A) (b : CSS.Complete B) (p : horizontal A ⟶ horizontal B) :
    ∃ f : Hom A B, Related (horizontalMap f) p := by
  let _ := underlying b
  obtain ⟨q,rfl⟩ := extend_horizontal a p
  exact diagonal_descent b q (respects a q)

theorem invertible_iff (a : CSS.Complete A) (b : CSS.Complete B) (f : Hom A B) :
    Invertible f ↔ Categorical (horizontalMap f) := by
  refine ⟨Bisimplicial.Underlying.categorical a b,?_⟩
  intro h
  let _ := underlying a
  let _ := underlying b
  obtain ⟨p,l,r⟩ := h.inverse
  obtain ⟨g,t⟩ := horizontal_full b.fibrant a p
  refine ⟨g,(homotopic_iff a.fibrant a).mpr ?_,(homotopic_iff b.fibrant b).mpr ?_⟩
  · exact SimplicialHo.Same.related (f := 𝟙 (horizontal A)) (g := horizontalMap f ≫ horizontalMap g)
      ⟨l.some ≪≫ (t.same.left (r := horizontalMap f)).some.symm⟩
  exact SimplicialHo.Same.related (f := 𝟙 (horizontal B)) (g := horizontalMap g ≫ horizontalMap f)
    ⟨r.some ≪≫ (t.same.right (r := horizontalMap f)).some.symm⟩

end
end WeakUnits.Geometry.Rectangular
