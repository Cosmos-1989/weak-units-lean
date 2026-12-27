module
public import Geometry.DiagonalQuasicategory

@[expose] public section

/-! # Walking isomorphisms on horizontal rows and diagonals -/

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

def walkDiag (t : Hom (prod CSS.walking A) B) : interval ⊗ diag A ⟶ diag B where
  app _ := ↾fun z => ⟨t.app (z.1.down,z.2.down)⟩
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro z
    exact ULift.ext (t.nat (hor (delta d.unop)) (delta d.unop) (z.1.down,z.2.down))

theorem related_diag {f g : Hom A B} (h : Homotopic f g) (d : Fibrant B) :
    Related (onDiag f) (onDiag g) := by
  obtain ⟨w,rfl,rfl⟩ := h.walking d
  exact ⟨walkDiag w,rfl,rfl⟩

def walkRow (t : Hom (prod CSS.walking A) B) : interval ⊗ horizontal A ⟶ horizontal B where
  app n := ↾fun z => t.app (p := (n.unop.len,())) (k := 0) (z.1.down,z.2)
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro z
    exact t.nat (hor (delta d.unop)) (Delta.ident 0) (z.1.down,z.2)

theorem related_row {f g : Hom A B} (h : Homotopic f g) (d : Fibrant B) :
    Related (horizontalMap f) (horizontalMap g) := by
  obtain ⟨w,rfl,rfl⟩ := h.walking d
  exact ⟨walkRow w,rfl,rfl⟩

theorem related_sample {f g : Hom K (diagonal A)} (h : Homotopic (place f) (place g))
    (d : Fibrant A) : Related (Large.induced f) (Large.induced g) := by
  have e : Related (Large.induced (sample (place f))) (Large.induced (sample (place g))) :=
    Joyal.related_post (Joyal.related_pre (related_diag h d)
      (Large.induced (Embedding.unit K) ≫ (wrap (spread K)).hom)) (wrap A).inv
  rwa [Embedding.sample_place,Embedding.sample_place] at e

theorem related_taken {f g : Hom K (front A)} (h : Homotopic (flatten f) (flatten g))
    (d : Fibrant A) : Related (Large.induced f) (Large.induced g) := by
  have e : Related (Large.induced (takeRow (flatten f))) (Large.induced (takeRow (flatten g))) :=
    related_row h d
  rwa [Embedding.taken,Embedding.taken] at e

def embed (A : Space.{1} 1) : horizontal A ⟶ diag A :=
  Large.induced (includeRow A) ≫ (wrap A).hom

theorem embed_natural (f : Hom A B) :
    horizontalMap f ≫ embed B = embed A ≫ onDiag f := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  exact ULift.ext (f.nat (hor (Delta.ident k.unop.len)) (Delta.drop _) x).symm

end
end WeakUnits.Geometry.Rectangular
