module
public import WeakUnits.SpaceAssembly

@[expose] public section

/-! # Filling the two-positions of an actual base with labelled top strings -/
namespace WeakUnits.Rewriting.Strict3
open Theta Interval Stack CutMaps
variable {E : Type} {M : Strict3 E} {a : M.high.hom}

structure Presentation (M : Strict3 E) (a : M.high.hom) where
  shape : Roof
  label : M.Sheet shape
  total : label.principal = a
  pos : label.Positive

namespace Presentation
variable {p q : M.Presentation a}

theorem ext (h : (⟨p.shape,p.label⟩ : Σ X, M.Sheet X) = ⟨q.shape,q.label⟩) : p = q := by
  cases p; cases q; cases h; rfl

noncomputable def base (p : M.Presentation a) : Over M.high.stack a :=
  ⟨_,p.label.down,p.total,p.pos.1,p.pos.2.1⟩

abbrev Entries (M : Strict3 E) {a : M.high.hom} (b : Over M.high.stack a) :=
  ∀ i, Column M.direct (b.label.tile i)

noncomputable def columns (p : M.Presentation a) : Entries M p.base :=
  fun i => ⟨_,(p.label.side i.1).string i.2,((p.label.side i.1).base_edge i.2).symm,
    p.pos.2.2 _ _⟩

variable {b : Over M.high.stack a}

noncomputable def row (b : Over M.high.stack a) (i : Fin b.shape.len) :
    Column M.high.vertical (b.label.base.edge i) :=
  ⟨_,b.label.string i,(b.label.base_edge i).symm,b.live i⟩

noncomputable def strands (v : Entries M b) (i : Fin b.shape.len) :
    Over.Strands M.direct (row b i) := fun j => v ⟨i,j⟩

def shapeOf (v : Entries M b) : Roof :=
  ⟨b.shape.len,fun i => ⟨Shape.len (b.shape.slot i),fun j => OrdinalShape.std (v ⟨i,j⟩).n⟩⟩

noncomputable def present (v : Entries M b) : M.Sheet (shapeOf v) where
  obj _ _ := ()
  col i := Over.present (M.grouped .vertical) (strands v i)
  src _ := rfl
  dst _ := rfl

theorem down_present (v : Entries M b) :
    (present v).down = b.label := by
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  exact Over.present_base (M.grouped .vertical) (strands v i)

noncomputable def assemble (v : Entries M b) : M.Presentation a where
  shape := shapeOf v
  label := present v
  total := (congrArg (fun s => (Label.base s).total) (down_present v)).trans b.total
  pos := by
    have g : (present v).down.base.Positive := by erw [down_present]; exact b.basePos
    have t (i : Fin b.shape.len) : ((present v).down.string i).Positive := by
      erw [down_present]; exact b.live i
    exact ⟨g,t,fun i j => (v ⟨i,j⟩).pos⟩

theorem assembled (p : M.Presentation a) : assemble p.columns = p := by
  apply ext
  apply congrArg (Sigma.mk p.shape)
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  exact Enriched.Panel.ext (A := M.inside) (fun j hj => (p.label.side i).base_vertex j hj)
    (fun _ => rfl)

theorem read_assemble (v : Entries M b) :
    (⟨(assemble v).base,(assemble v).columns⟩ : Σ u : Over M.high.stack a, Entries M u) =
      ⟨b,v⟩ := by
  have g (l : Label M.high.stack b.shape) (e : l = b.label)
      (t : l.base.total = a) (z : l.base.Positive) (r : ∀ i, (l.string i).Positive)
      (c : ∀ i, (v i).path.total = l.tile i) :
      (⟨⟨_,l,t,z,r⟩,fun i => ⟨_,(v i).path,c i,(v i).pos⟩⟩ :
        Σ u : Over M.high.stack a, Entries M u) = ⟨b,v⟩ := by
    subst l
    rfl
  exact g (present v).down (down_present v) (assemble v).total (assemble v).pos.1
    (assemble v).pos.2.1 (fun i => ((present v).side i.1 |>.base_edge i.2).symm)

end Presentation
end WeakUnits.Rewriting.Strict3
