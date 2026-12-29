module
public import Geometry.MovingEdgeParameters

@[expose] public section

/-! # Changing parameters or targets in families of paths -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue tensorMap)
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

def families (e : Fin 2 → U.obj 0) (K : SSet.{0}) :
    (K ⟶ diagram (fixed e)) ≃ Homotopy e K := by
  let f : Pasting.Map (fromSet K) (fixed e) ≃
      {p : Pasting.Map (Theta.times (Pasting.simplex 1) (fromSet K)) U // Ends e p} :=
    ⟨fun z => ⟨flatten z,fixed_at z⟩,fun z => enclose z.val z.property,
      enclose_flatten,fun z => Subtype.ext (flatten_enclose z.val z.property)⟩
  refine ((moving K _).trans f).trans (Equiv.subtypeEquiv (free K U) ?_)
  intro p
  apply forall_congr'
  intro j
  rw [← (moving K U).symm.injective.eq_iff,free_end,free_const]

theorem varyParam (e : Fin 2 → U.obj 0) (p : K ⟶ diagram (fixed e)) (i : L ⟶ K) :
    (families e L (i ≫ p)).val = Δ[1] ◁ i ≫ (families e K p).val :=
  rfl

theorem varySpace (e : Fin 2 → U.obj 0) (p : K ⟶ diagram (fixed e)) (v : Pasting.Map U V) :
    (families _ K (p ≫ arrow (pushPath v e))).val = (families e K p).val ≫ arrow v :=
  rfl

end Prescribed
end
end WeakUnits.Geometry.Sites
