module
public import WeakUnits.AdjointPair
public import WeakUnits.ReverseResolution
public import WeakUnits.OrdinaryDiagramInverses
public import WeakUnits.OrdinarySection

@[expose] public section

/-! # Coherent inverses after localizing the two relative functors -/

namespace WeakUnits.Ordinary
open Rezk Rezk.Kan
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
noncomputable section
namespace DiagramInverses
variable (d : DiagramInverses F G)
include d

theorem reverse_nerve (c : WeakLaws C) (e : WeakLaws D) : Resolved (nerveMap G) := by
  apply reverse_resolve (f := nerveMap F)
  · exact Selected.localize (F := F.follow G) (fun x => (d.1 _ (Selected.expand x)).homotopy c)
  exact (Selected.chain e d.2.global_chain).symm

theorem reverse_localization (c : WeakLaws C) (e : WeakLaws D)
    (i : MG.Ids C) (j : MG.Ids D) : MG.Equivalence G :=
  (MG.standard _ j i).mp (CSS.of_resolved (d.reverse_nerve c e).joint)

theorem adjoint : Nonempty (AdjointPair F.induced G.induced) := by
  obtain ⟨q,s⟩ := (ordinary_section F G d.2.global_chain.global).1
  exact adjoint_pair d.ordinary.1 q s

theorem reverse_ordinary : Equivalence G.induced :=
  let ⟨p⟩ := d.adjoint
  p.swap.equivalence

/-- Global comparison of the localized composites on every vertical
fibrant target, including ones that are not complete Segal spaces. -/
theorem on_targets (c : WeakLaws C) (e : WeakLaws D)
    {Z : Tamsamani.Space.{1} 1} (k : Fibrant Z) (a : Tamsamani.Hom (Rezk.nerve C) Z) :
    Homotopic ((nerveMap (F.follow G)).comp a) a :=
  global_after (f := nerveMap F) (g := nerveMap G)
    (Selected.localize (F := F.follow G) (fun x => (d.1 _ (Selected.expand x)).homotopy c))
    (Selected.chain e d.2.global_chain).symm k a

end DiagramInverses
end
end WeakUnits.Ordinary
