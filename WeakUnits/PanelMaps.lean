module
public import WeakUnits.PanelsOver

@[expose] public section

/-! # Assembly and disassembly of active two-dimensional shape maps -/
namespace WeakUnits.Interval.Stack.Over
open Theta Pasting CutMaps Words Cutting
variable {C G : Type} {M : Model G C} {K : Book M} {A B : Category C} {a : C}
    {T : Stack A B} {p q : Over T a} {e : Column.Refines p.base q.base}

abbrev Maps (p q : Over T a) (e : Column.Refines p.base q.base) :=
  ∀ i j, Cross e.map i j → Arrow (p.columns i).n (q.columns j).n

noncomputable def lift (f : Maps p q e) : Hom p.shape q.shape where
  outer := e.map
  inner i j h := OrdinalShape.map _ _ (f i j h)

def Active (f : Maps p q e) := ∀ i j h, Support.Ordinal.Active (f i j h)

theorem active_iff {f : Maps p q e} :
    (Support.thetaSystem 2).active (lift f) ↔ Active f :=
  ⟨fun u i j h => (u.2 i j h).1,
    fun t => ⟨e.active,fun i j h => (OrdinalShape.active_iff _).mpr (t i j h)⟩⟩

theorem recovers (L : Length B) {f : Hom p.shape q.shape}
    (u : (Support.thetaSystem 2).active f) (h : q.label.pull f = p.label)
    (e : Column.Refines p.base q.base) : ∃ t : Maps p q e, lift t = f := by
  have r : f.outer = e.map :=
    e.unique L u.1 ((q.label.res_base u).symm.trans (congrArg Label.base h))
  refine ⟨fun i j k => Hom.outer (f.inner i j (r.symm ▸ k)),Hom.ext r.symm ?_⟩
  intro i j a b
  exact OrdinalShape.ext rfl

theorem actual_base {f : Maps p q e} (u : Active f) :
    (q.label.pull (lift f)).base = p.label.base :=
  (q.label.res_base (active_iff.mpr u)).trans e.value

theorem actual_parts (f : Maps p q e) (i k l r s) (v : Fin q.shape.len → C)
    (g : ∀ j h, v j = ((q.columns j).path.res (f i j h)).part k l r s) :
    ((q.label.pull (lift f)).string i).part k l r s =
      q.label.base.portion e.map i v := by
  apply Eq.symm
  let t := T.enriched.pick (lift f) i
  apply Chain.portion_eq (q := q.label.slice t k l r s)
  · intro l h
    exact (q.label.base_vertex l h).trans (q.label.slice_vertex _ _ _ _ _ _ _).symm
  intro j h
  erw [Label.slice_edge,g j h,show t j = _ from T.enriched.picked (lift f) h]
  rfl

theorem evaluates (L : Length B) (H : Attached K A) (V : Lower K B)
    {f : Maps p q e} (u : Active f) :
    (Column.assembly L T H V a).Evaluates H (b := p.base) (c := q.base)
      p.columns q.columns e f (fun i => (q.label.pull (lift f)).string i) := by
  apply Assembly.evaluates_of_parts
  · intro i
    exact ((q.label.pull _).base_edge i).symm.trans
      (congrArg (fun z => Chain.edge z i) (actual_base u))
  · exact actual_parts f
  exact u

theorem matches_iff (L : Length B) (H : Attached K A) (V : Lower K B)
    {f : Maps p q e} (u : Active f) :
    q.label.pull (lift f) = p.label ↔
      (Column.assembly L T H V a).Tracks H (b := p.base) (c := q.base)
        p.columns q.columns e f := by
  refine Iff.trans ?_ (evaluates L H V u).tracks
  constructor
  · intro h i
    exact congrArg (fun z => Label.string z i) h.symm
  intro h
  apply Enriched.Panel.ext
  · intro i hi
    exact ((q.label.pull _).base_vertex _ _).symm.trans
      ((congrArg (fun z => Chain.vertex z i hi) (actual_base u)).trans (p.label.base_vertex _ _))
  exact fun i => (h i).symm

end WeakUnits.Interval.Stack.Over
