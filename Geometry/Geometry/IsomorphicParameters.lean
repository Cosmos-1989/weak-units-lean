module
public import Geometry.EssentialImage

@[expose] public section

/-! # Testing a natural transformation on any essentially surjective family -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn Same interval bit atBit)
variable {X Y Z T K : SSet.{u}}
namespace Image
open SSet.HomotopyCategory (mk)

open Joyal.Prism (atPoint Good endAt)

def segment (p : Δ[1] ⊗ X ⟶ Y) (x : X _⦋0⦌) : Δ[1] ⟶ Y :=
  (vertices Δ[1] Y).symm ((curry p).app _ x)

theorem segment_value (p : Δ[1] ⊗ X ⟶ Y) (x : X _⦋0⦌) :
    atPoint p x = (segment p x).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
  have e := exchange_evaluate (curry p) x
  rw [exchangeDiagrams,uncurry_curry] at e
  rw [segment,← e]
  exact (congrArg (fun a => atPoint a x) (untranspose_back p).symm).trans (component _ _)

theorem Linked.atPoint [Y.Quasicategory] {x y : X _⦋0⦌} (e : Linked (X := X) x y)
    (p : Δ[1] ⊗ X ⟶ Y) :
    IsoEdge (X := Y) (atPoint p x) ↔ IsoEdge (X := Y) (atPoint p y) := by
  have s := e.map (curry p)
  have n (x : X _⦋0⦌) : SimplicialHo.named (segment p x) =
      mk (X := diagrams Δ[1] Y) ((curry p).app _ x) :=
    congrArg (mk (X := diagrams Δ[1] Y)) ((vertices _ _).apply_symm_apply _)
  have t : Same (segment p x) (segment p y) := ⟨eqToIso (n x) ≪≫ s.some ≪≫ eqToIso (n y).symm⟩
  rw [segment_value,segment_value]
  exact related_iff_isoEdge t.related _

theorem at_pre (f : K ⟶ X) (p : Δ[1] ⊗ X ⟶ Y) (k : K _⦋0⦌) :
    atPoint (Δ[1] ◁ f ≫ p) k = atPoint p (f.app _ k) := by
  exact congrArg (fun z => p.app (op ⦋1⦌) (Large.encode (Tamsamani.Delta.ident 1),z))
    (SSet.σ_naturality_apply (n := 0) f 0 k)

theorem onto_test [Y.Quasicategory] {f : K ⟶ X} (h : Onto f) (p : Δ[1] ⊗ X ⟶ Y) :
    Good (Δ[1] ◁ f ≫ p) ↔ Good p := by
  constructor
  · intro t x
    obtain ⟨k,u⟩ := h x
    apply (u.atPoint p).mp
    rw [← at_pre]
    exact t k
  intro t k
  rw [at_pre]
  exact t _

end Image
end
end WeakUnits.Geometry.Joyal
