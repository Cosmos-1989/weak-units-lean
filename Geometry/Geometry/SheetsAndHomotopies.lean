module
public import Geometry.HorizontalIntervals

@[expose] public section

/-! # Maps out of discrete horizontal sheets detect homotopies through the walking isomorphism -/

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

open Rezk.Kan.Embedding (sheets)

def visible (f : Hom (sheet K) B) : Large.nerve K ⟶ horizontal B :=
  Large.induced (takeRow f)

theorem visible_injective {f g : Hom (sheet K) B} (e : visible f = visible g) : f = g := by
  have v : takeRow f = takeRow g := by
    apply Hom.ext
    intro p k x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋k⦌)) x
  exact (Embedding.flattened f).symm.trans ((congrArg flatten v).trans (Embedding.flattened g))

theorem visible_surjective (f : Large.nerve K ⟶ horizontal B) :
    ∃ g : Hom (sheet K) B, visible g = f := by
  let g : Hom K (front B) :=
    ⟨fun {_ k} x => f.app (op ⦋k⦌) x,
      fun _ s x => ConcreteCategory.congr_hom (f.naturality (simplex s).op) x⟩
  exact ⟨flatten g,congrArg Large.induced (Embedding.taken g)⟩

theorem visible_iff (d : CSS.Complete B) {f g : Hom (sheet K) B} :
    Homotopic f g ↔ Related (visible f) (visible g) := by
  constructor
  · intro h
    exact related_row h d.fibrant
  · rintro ⟨t,l,r⟩
    have a : MG.endAt (roll t) 0 = f := visible_injective ((at_roll t 0).trans l)
    have b : MG.endAt (roll t) 1 = g := visible_injective ((at_roll t 1).trans r)
    rw [← a,← b]
    exact roll_path d t

theorem visible_turn (c : Comparison B) (f : Hom A B) :
    Large.induced (includeRow A) ≫ visible (turn c f) = horizontalMap f := by
  change visible ((sheets (includeRow A)).comp (turn c f)) = _
  rw [Embedding.turn_start]
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  have e : (Embedding.bottom A).app (p := (k.unop.len,())) (k := 0) x = x :=
    (congrArg (fun s => A.res (Op.ident (MG.key k.unop.len)) s x)
      (Delta.to_zero (Delta.ident 0)).symm).trans (A.ident x)
  exact congrArg (f.app (p := (k.unop.len,())) (k := 0)) e

end
end WeakUnits.Geometry.Rectangular
