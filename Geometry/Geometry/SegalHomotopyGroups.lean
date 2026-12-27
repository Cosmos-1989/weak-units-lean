module
public import Geometry.SegalVertexFibration
public import Geometry.PathGroupoids
public import Geometry.RealizedStringNerve
public import Geometry.LargeTransfer

@[expose] public section

/-! # Homotopy invariants of the actual maps on fixed-vertex fibres -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan (Fibrant Invertible)
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace SegalFibre
variable {m n k : ℕ} {X Y Z : Space.{1} 1} {K : SSet.{1}}

open scoped Topology Topology.Homotopy
variable {L : SSet.{1}}

abbrev geom (K : SSet.{1}) := SSet.toTop.obj K

abbrev geomMap (g : K ⟶ L) : C(geom K,geom L) := (SSet.toTop.map g).hom

/-- All isomorphisms are induced by the indicated simplicial map. -/
structure Detected (g : K ⟶ L) : Prop where
  homotopy : Large.IsHomotopyEquivalence g
  simplicial : Function.Bijective (SSet.mapπ₀ g)
  fundamental : (SSet.mapFundamentalGroupoid g).IsEquivalence
  realized : ∃ E : ContinuousMap.HomotopyEquiv (geom K) (geom L),
    E.toFun = geomMap g
  components : ∃ e : ZerothHomotopy (geom K) ≃ₜ ZerothHomotopy (geom L),
    ∀ x, e (.mk x) = .mk (geomMap g x)
  groups : ∀ (x : geom K) (n : ℕ),
    ∃ e : π_ (n+1) (geom K) x ≃* π_ (n+1) (geom L) (geomMap g x),
    ∀ p : Ω^ (Fin (n+1)) (geom K) x, e ⟦p⟧ = ⟦Based.image (geomMap g) p⟧

theorem detect {P Q : Space.{1} 0} {f : Tamsamani.Hom P Q} (d : Invertible f) :
    Detected (Large.induced f) := by
  let E := Large.equivalenceOfMaps (f := f) fun Z => (d.before (Large.singular Z)).zero
  have h := Large.homotopy_equivalence.mp d
  exact ⟨h, h.components, h.groupoid, ⟨E,rfl⟩, ⟨Based.componentIso E,fun _ => rfl⟩,
    fun x n => ⟨Based.groupIso (Fin (n+1)) E x,fun p => Based.groupIso_apply E p⟩⟩

theorem detect_string {g : Tamsamani.Hom X Y} (d : MG.DK g) (a : Tuple X m) :
    Detected (push g a) := detect (d.strings a)

end SegalFibre
end
end WeakUnits.Geometry.Bisimplicial
