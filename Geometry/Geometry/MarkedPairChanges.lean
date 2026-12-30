module
public import Geometry.BivariantEquivalences
public import Geometry.BoundaryTestChanges
public import Geometry.FullThetaTarget
public import Mathlib.CategoryTheory.Localization.Prod

@[expose] public section

/-! # Simultaneous weak changes of inputs act by equivalences of the test spaces -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
variable {a b : Pairs n} {X Y : PositiveDiagram n}
open Presented (completeTheta)

def sourceWeak (n : ℕ) := (pointwise (theta n)).inverseImage (realization n)
def targetWeak (n : ℕ) := (pointwise (theta n)).inverseImage (tests n).ι
abbrev changes (n : ℕ) := (sourceWeak n).op.prod (targetWeak n)

theorem source_test (p : X ⟶ Y) :
    sourceWeak n p ↔ ∀ T : Targets n, Small.weak (pre ((realization n).map p) T.obj) := by
  have e := (completeTheta n).on_models ((realization n).map p)
    (complete X.marking) (complete Y.marking)
  exact e.symm.trans ⟨fun h T => h _ T.property,fun h T k => h ⟨T,k⟩⟩

theorem mapping_change (p : a ⟶ b) (v : changes n p) :
    Equivalent ((mappings n).map p) := by
  have k : Complete (value a) := a.2.property
  have l : Complete (value b) := b.2.property
  have h := (source_test p.1.unop).mp v.1 a.2
  have t := (Small.weak_between _ (Fibrant.mapping k.1 _) (Fibrant.mapping k.1 _)).mp h
  exact equivalent ((Small.equivalence.mp t).comp
    (Skeleton.post_equiv ((realization n).obj b.1.unop) k.1 l.1 (p := p.2.hom) v.2))

theorem transfer {F G : Pairs n ⥤ SSet.{0}} (t : F ⟶ G) (e : ∀ i, Equivalent (t.app i))
    (p : a ⟶ b) : Equivalent (F.map p) ↔ Equivalent (G.map p) := by
  have i := Small.equivalence.mp (e a).simplicial
  have j := Small.equivalence.mp (e b).simplicial
  have u : (extract (F.map p)).thenMap (extract (t.app b)) =
      (extract (t.app a)).thenMap (extract (G.map p)) := congrArg extract (t.naturality p)
  exact ⟨fun l => equivalent (Pasting.HEquiv.cancel_left i
    (u ▸ (Small.equivalence.mp l.simplicial).comp j)),
    fun l => equivalent (Pasting.HEquiv.cancel_right j
      (u.symm ▸ i.comp (Small.equivalence.mp l.simplicial)))⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
