module
public import Geometry.ContractIncoming
public import Geometry.MoveEquivalence
public import Geometry.DirectHorizontalComparison

@[expose] public section

/-! # A terminal vertex defined by contractible mapping spaces and its invariance under equivalence -/

namespace WeakUnits.Geometry.Localization.TerminalPrism
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Tamsamani (Delta)
open Large (encode decode simplex delta)
open Joyal.Alternating (cut cut_comp cut_map)
open Joyal.Prism (atPoint endAt stamp)
open Rectangular (pairVertices MappingSpace Maps Fixed evaluateSimplex evaluate_fixed)
variable {X Y : SSet.{1}} {x t : X _⦋0⦌} {n k : ℕ}

open Bisimplicial.SegalFibre (Detected detect geom)

def IsTerminalVertex (X : SSet.{1}) (t : X _⦋0⦌) : Prop :=
  ∀ x : X _⦋0⦌, Large.IsHomotopyEquivalence (forget (incoming X x t))

theorem isTerminalVertex (p : TerminalPrism X t) : IsTerminalVertex X t :=
  fun x => p.contracts x

theorem terminal_of_map [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : SimplicialHo.Categorical f) (v : IsTerminalVertex Y (f.app _ t)) :
    IsTerminalVertex X t := by
  intro x
  let a := ends X x t
  let b := ends Y (f.app _ x) (f.app _ t)
  have e : Rectangular.images f a = b := by
    funext i
    unfold a b ends Rectangular.images pairVertices
    split <;> rfl
  let p := Rectangular.sendMaps f a b e
  have d := Rectangular.sendMaps_detected h a b e
  have w : p ≫ forget (Maps b) = forget (Maps a) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have r := Large.detect_composite (A := Rectangular.mapData a) (B := Rectangular.mapData b)
    (C := Large.large Δ[0]) (f := p) (p := forget (Maps b))
    d.homotopy (v (f.app _ x))
  exact (congrArg Large.IsHomotopyEquivalence w).mp r.homotopy

theorem terminal_of_iso [X.Quasicategory] {y : X _⦋0⦌} (e : X.Edge t y)
    (h : IsIso (SSet.HomotopyCategory.homMk e)) (v : IsTerminalVertex X y) :
    IsTerminalVertex X t := by
  obtain ⟨f,r,_,u⟩ := Joyal.move_vertex e h
  exact terminal_of_map f u (r.symm ▸ v)

theorem detected (v : IsTerminalVertex X t) (x : X _⦋0⦌) :
    Detected (forget (incoming X x t)) :=
  detect (P := Rectangular.mapData (ends X x t)) (Q := Large.large Δ[0])
    (f := Large.back (forget (incoming X x t))) (Large.homotopy_equivalence.mpr (v x))

theorem realized (v : IsTerminalVertex X t) (x : X _⦋0⦌) :
    ContractibleSpace (geom (incoming X x t)) := by
  obtain ⟨h,_⟩ := (detected v x).realized
  have : ContractibleSpace (geom (Δ[0] : SSet.{1})) := by
    unfold geom
    infer_instance
  exact h.contractibleSpace

end
end WeakUnits.Geometry.Localization.TerminalPrism
