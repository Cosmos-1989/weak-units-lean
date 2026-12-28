module
public import Geometry.MappingTerminal
public import Geometry.EssentialImage

@[expose] public section

/-! # A categorical equivalence preserves and reflects terminal vertices -/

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

open Joyal.Image (Linked link)

theorem terminal_of_link [X.Quasicategory] {y : X _⦋0⦌}
    (r : Linked (X := X) t y) (v : IsTerminalVertex X y) : IsTerminalVertex X t := by
  obtain ⟨i⟩ := r
  obtain ⟨f,e⟩ := SimplicialHo.single (K := X) (x := t) (y := y) i.hom
  exact terminal_of_iso f (by rw [e]; infer_instance) v

theorem terminal_iff [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : SimplicialHo.Categorical f) (t : X _⦋0⦌) :
    IsTerminalVertex X t ↔ IsTerminalVertex Y (f.app _ t) := by
  refine ⟨fun v => ?_,terminal_of_map f h⟩
  obtain ⟨g,r⟩ := SimplicialHo.categorical_iff.mp h
  have a : SimplicialHo.Inverses g f := ⟨r.counit,r.unit⟩
  exact terminal_of_map g a.categorical (terminal_of_link (link r.unit t).symm v)

/-- Both the simplicial contraction and contractibility in topological spaces. -/
theorem incoming_contractible [X.Quasicategory] (v : IsTerminalVertex X t) (x : X _⦋0⦌) :
    SSet.KanComplex (incoming X x t) ∧
    Bisimplicial.SegalFibre.Detected (forget (incoming X x t)) ∧
    ContractibleSpace (Bisimplicial.SegalFibre.geom (incoming X x t)) :=
  ⟨Rectangular.maps_kan (ends X x t),detected v x,realized v x⟩

end
end WeakUnits.Geometry.Localization.TerminalPrism
