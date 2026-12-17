module
public import WeakUnits.ColumnBases

@[expose] public section

/-! # Nondegenerate two-dimensional presentations over a fixed arrow -/
namespace WeakUnits.Interval.Stack
open Theta Pasting CutMaps
variable {C : Type} {A B : Category C} {T : Stack A B} {a : C}

structure Over (T : Stack A B) (a : C) where
  shape : Board
  label : Label T shape
  total : label.base.total = a
  basePos : label.base.Positive
  live : ∀ i, (label.string i).Positive

namespace Over
variable {p q : Over T a}

theorem ext (h : (⟨p.shape,p.label⟩ : Σ X, Label T X) = ⟨q.shape,q.label⟩) : p = q := by
  cases p; cases q
  cases h
  rfl

noncomputable def base (p : Over T a) : Column B a :=
  ⟨_,p.label.base,p.total,p.basePos⟩

abbrev Strands (A : Category C) (b : Column B a) := ∀ i, Column A (b.path.edge i)

noncomputable def columns (p : Over T a) : Strands A p.base :=
  fun i => ⟨_,p.label.string i,(p.label.base_edge i).symm,p.live i⟩

def shapeOf {b : Column B a} (v : Strands A b) : Board :=
  ⟨b.n,fun i => OrdinalShape.std (v i).n⟩

def present {b : Column B a} (T : Stack A B) (v : Strands A b) : Label T (shapeOf v) where
  obj := b.path.vertex
  col i := (v i).path
  src i := (congrArg B.src (v i).total).trans (b.path.edge_src i)
  dst i := (congrArg B.dst (v i).total).trans (b.path.edge_dst i)

theorem present_base {b : Column B a} (T : Stack A B) (v : Strands A b) :
    (present T v).base = b.path := by
  apply Chain.eq_edge
  · intro i
    rw [Label.base_edge]
    exact (v i).total
  exact (present T v).base.total_src.trans (((present T v).base_vertex _ _).trans b.path.total_src.symm)

def assemble {b : Column B a} (T : Stack A B) (v : Strands A b) : Over T a where
  shape := shapeOf v
  label := present T v
  total := (congrArg Chain.total (present_base T v)).trans b.total
  basePos := (present_base T v).symm ▸ b.pos
  live i := (v i).pos

theorem assembled (p : Over T a) : assemble T p.columns = p := by
  apply ext
  apply congrArg (Sigma.mk p.shape)
  refine Enriched.Panel.ext (fun i hi => p.label.base_vertex i hi) (fun _ => rfl)

theorem read_assemble {b : Column B a} (v : Strands A b) :
    (⟨(assemble T v).base,(assemble T v).columns⟩ : Σ u : Column B a, Strands A u) =
      ⟨b,v⟩ := by
  let r := present T v
  have lemmaEq (g : Chain B b.n) (h : g = b.path) (t : g.total = a) (w : g.Positive)
      (c : ∀ i, (v i).path.total = g.edge i) :
      (⟨⟨_,g,t,w⟩,fun i => ⟨_,(v i).path,c i,(v i).pos⟩⟩ : Σ u : Column B a, Strands A u) =
        ⟨b,v⟩ := by
    subst g
    rfl
  exact lemmaEq r.base (present_base T v) (assemble T v).total (assemble T v).basePos
    (fun i => (r.base_edge i).symm)

def Refines (p q : Over T a) :=
  ∃ f : Hom p.shape q.shape, (Support.thetaSystem 2).active f ∧ q.label.pull f = p.label

def all (T : Stack A B) (a : C) : Thin where
  Obj := Over T a
  le := Refines
  refl p := ⟨_,(Support.thetaSystem 2).active_id _,p.label.ident⟩
  trans := by
    rintro p q r ⟨f,h,e⟩ ⟨g,k,d⟩
    exact ⟨_,(Support.thetaSystem 2).active_mul h k,
      (Enriched.Panel.comp f g r.label).symm.trans ((congrArg (Label.pull f) d).trans e)⟩

theorem lower {f : Hom p.shape q.shape} (u : (Support.thetaSystem 2).active f)
    (e : q.label.pull f = p.label) : Column.Refines p.base q.base :=
  ⟨f.outer,u.1,(q.label.res_base u).symm.trans (congrArg Label.base e)⟩

end Over
end WeakUnits.Interval.Stack
