module
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # The diagram criterion for multiplicative classes of weak arrows

A relative zigzag already supplies a relative functor at each vertex.
Composing two weak arrows constructs the vertical edge of a prism.
No cancellation of weak arrows is needed. -/

namespace WeakUnits.Ordinary
open Rezk Rezk.Kan Tamsamani Tamsamani.Transfer
open Tamsamani.Recursive (Closed gridHomotopy)
open CutMaps (thenMap)
noncomputable section
variable {C D : Relative.{1,0}} {A : Relative.{0,0}}
    {F : RelFun C D} {G : RelFun D C}

/-- The vertical homotopy on the Rezk nerves of two small diagrams. -/
theorem Zigzag.homotopy_of_closed {u v : RelFun A C} (t : Zigzag u v) (c : Closed C) :
    Homotopic (nerveMap u) (nerveMap v) := by
  induction t with
  | step e =>
    apply Homotopic.of_edge
      { app := fun x => gridHomotopy c (A := send _ x.2) (B := send _ x.2)
          (Selected.diagram ⟨e.val,e.weak,e.natural⟩ x.2)
          (thenMap (ordinalMap x.1) Rezk.time)
        nat := fun _ _ _ => rfl }
    · rfl
    · rfl
  | refl => exact .refl _
  | rev _ a => exact .symm a
  | join _ _ a b => exact .trans a b

namespace DiagramInverses
variable (e : DiagramInverses F G)
include e

/-- The first comparison is local on small families of simplices. The
second comparison is global and acts on all simplices at once. -/
theorem comparisons_of_closed (c : Closed C) (d : Closed D) :
    Local (Hom.id (Rezk.nerve C)) ((nerveMap F).comp (nerveMap G)) ∧
    Homotopic (Hom.id (Rezk.nerve D)) ((nerveMap G).comp (nerveMap F)) :=
  ⟨Selected.localize (F := F.follow G)
    (fun x => (e.1 _ (Selected.expand x)).homotopy_of_closed c),
    of_path (e.2.global_chain.nervePath d)⟩

/-- The same two functors work for both marked mapping spaces and the
ordinary localization. Weak arrows need only form wide subcategories. -/
theorem localize_multiplicative (c : Closed C) (d : Closed D)
    (i : MG.Ids C) (j : MG.Ids D) : LocalizedInverses F G := by
  obtain ⟨l,r⟩ := e.comparisons_of_closed c d
  have t : Resolved (nerveMap F) := resolve (g := nerveMap G) l r.symm
  refine ⟨t,reverse_resolve (f := nerveMap F) l r.symm,?_,e.adjoint⟩
  intro Z k
  have a : Homotopic (Hom.id _) ((Kan.pre (nerveMap F) Z).comp (Kan.pre (nerveMap G) Z)) :=
    r.before Z
  have b : Homotopic (Hom.id _) ((Kan.pre (nerveMap G) Z).comp (Kan.pre (nerveMap F) Z)) :=
    (Kan.mapping t.joint k.fibrant).reflect_pre (a.post (Kan.pre (nerveMap F) Z))
  exact ⟨MG.transfer_homotopy j k a,MG.transfer_homotopy i k b⟩

end DiagramInverses
end
end WeakUnits.Ordinary
