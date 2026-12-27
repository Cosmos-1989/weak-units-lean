module
public import Geometry.HorizontalTesting
public import WeakUnits.TransposedDiagonal

@[expose] public section

/-! # Turning horizontal isomorphisms into vertical homotopies in a complete target -/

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

open MG.Axis (hor)
open SimplicialHo (arc)

def hold {K : Space.{1} 0} (x : K.pt () 0) :
    interval ⟶ interval ⊗ Large.nerve K where
  app n := ↾fun z => (z,K.res () (Delta.drop n.unop.len) x)
  naturality m n d := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Prod.ext rfl (K.comp () () (delta d.unop) (Delta.drop _) x).symm

theorem interval_weak (d : CSS.Complete B) (t : interval ⊗ Large.nerve K ⟶ horizontal B)
    (x : K.pt () 0) (s : Delta 1 1) :
    Weak B (t.app (op ⦋1⦌) (⟨s.app⟩,K.res () (Delta.drop 1) x)) := by
  have h : IsoEdge (X := interval.{1}) ⟨s.app⟩ := by
    have e : (⟨s.app⟩ : interval.{1} _⦋1⦌) = (arc (s.app 0) (s.app 1)).edge := by
      apply ULift.ext
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact Joyal.iso_arc _ _
  have u := h.map (hold (K := K) x ≫ t)
  exact (Bisimplicial.Underlying.weak_iff d (Joyal.edgeOf (X := horizontal B) _)).mpr u

def horizontalTime (t : interval ⊗ Large.nerve K ⟶ horizontal B) :
    Hom (front (prod (MG.block .hor 1) (sheet K))) (front B) where
  app {_ n} x := t.app (op ⦋n⦌) (⟨x.1.app⟩,x.2)
  nat {_ _ m n} _ s x := by
    let z : (interval ⊗ Large.nerve K) _⦋n⦌ := (⟨x.1.app⟩,x.2)
    exact ConcreteCategory.congr_hom (t.naturality (simplex s).op) z

def roll (t : interval ⊗ Large.nerve K ⟶ horizontal B) :
    Hom (prod (MG.block .hor 1) (sheet K)) B :=
  flatten (horizontalTime t)

theorem at_roll (t : interval ⊗ Large.nerve K ⟶ horizontal B) (i : Fin 2) :
    Large.induced (takeRow (K := K) (MG.endAt (roll t) i)) = atBit _ i ≫ t := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro z
  exact app_eq (n := 0) (Embedding.taken (horizontalTime t)) (p := ()) (k := k.unop.len)
    (Rezk.Kan.atTime i _,z)

theorem roll_path (d : CSS.Complete B) (t : interval ⊗ Large.nerve K ⟶ horizontal B) :
    Homotopic (MG.endAt (roll t) 0) (MG.endAt (roll t) 1) := by
  apply MG.change (MG.intervals d)
  intro x s
  have e := app_eq (n := 0) (Embedding.taken (horizontalTime t)) (p := ()) (k := 1) (s,K.res () (Delta.drop 1) x)
  exact (congrArg (MG.Weak B) e).mpr (interval_weak d t x s)

end
end WeakUnits.Geometry.Rectangular
