module
public import Geometry.DiagonalEquivalence

@[expose] public section

/-! # Strict realizations of functors on horizontal rows by maps of simplicial spaces -/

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

instance (A : Space.{1} 1) : CategoryTheory.Mono (embed A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro x y e
  let p := (k.unop.len,())
  let r : (diag A).obj k → (horizontal A).obj k := fun z =>
    A.res (Op.ident (n := 1) p) (Delta.point 0) z.down
  have h (z : (horizontal A).obj k) : r ((embed A).app k z) = z := by
    refine (A.comp (hor (Delta.ident k.unop.len)) (hor (Delta.ident k.unop.len))
      (Delta.point 0) (Delta.drop _) z).trans ?_
    exact (congrArg (fun t => A.res (Op.ident (n := 1) p) t z)
      (Delta.to_zero (Delta.ident 0)).symm).trans (A.ident _)
  exact (h x).symm.trans ((congrArg r e).trans (h y))

theorem extend_horizontal (d : Fibrant A) [X.Quasicategory] (f : horizontal A ⟶ X) :
    ∃ g : diag A ⟶ X, embed A ≫ g = f := by
  obtain ⟨r,k⟩ := inverses d
  obtain ⟨t,l,u⟩ := Joyal.related_post k.unit f
  obtain ⟨T,-,w⟩ := Joyal.interval_extension (embed A) t (r ≫ f) 1
    (u.trans (Category.assoc ..))
  exact ⟨atBit _ 0 ≫ T,show atBit _ 0 ≫ interval ◁ embed A ≫ T = _ from
    (congrArg (atBit _ 0 ≫ ·) w).trans l⟩

def tested (g : Hom A (nerve X)) : horizontal A ⟶ X :=
  embed A ≫ read g

theorem tested_pre (i : Hom A B) (g : Hom B (nerve X)) :
    tested (i.comp g) = horizontalMap i ≫ tested g := by
  rw [tested,read_pre,← Category.assoc,← embed_natural,Category.assoc,tested]

theorem tested_related {a b : Hom A (nerve X)} [X.Quasicategory] (h : Homotopic a b) :
    Related (tested a) (tested b) := by
  obtain ⟨t,rfl,rfl⟩ := h.single (fibrant X)
  have u := Joyal.Inv.related (time t) (time_good t)
  rw [time_at,time_at] at u
  exact Joyal.related_pre u (embed A)

theorem tested_onto (d : Fibrant A) [X.Quasicategory] (f : horizontal A ⟶ X) :
    ∃ g : Hom A (nerve X), tested g = f := by
  obtain ⟨t,r⟩ := extend_horizontal d f
  exact ⟨write t (respects d t),by rw [tested,read_write,r]⟩

end
end WeakUnits.Geometry.Rectangular
