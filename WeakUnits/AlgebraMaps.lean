module
public import WeakUnits.LowerLaws

@[expose] public section

/-! # Maps of strict monoidal categories over the given words -/
namespace WeakUnits.Rewriting

variable {E : Type} {A B C : Algebra E} {P : Rules}

namespace Algebra

def fits (A : Algebra E) (d : Axis) (x y : A.hom) := d = .vertical → A.dst x = A.src y

def prod (A : Algebra E) : Axis → A.hom → A.hom → A.hom
  | .horizontal => A.tensor
  | .vertical => A.seq

structure Hom (A B : Algebra E) where
  app : A.hom → B.hom
  src : ∀ a, B.src (app a) = A.src a
  dst : ∀ a, B.dst (app a) = A.dst a
  unit : ∀ x, app (A.id x) = B.id x
  seq : ∀ a b, A.dst a = A.src b → app (A.seq a b) = B.seq (app a) (app b)
  tensor : ∀ a b, app (A.tensor a b) = B.tensor (app a) (app b)

namespace Hom
variable (F : Hom A B)

def thenMap (G : Hom B C) : Hom A C where
  app a := G.app (F.app a)
  src a := (G.src _).trans (F.src a)
  dst a := (G.dst _).trans (F.dst a)
  unit x := by rw [F.unit,G.unit]
  seq a b e := by
    rw [F.seq a b e,G.seq _ _ (by rw [F.dst,F.src,e])]
  tensor a b := by rw [F.tensor,G.tensor]

def ident (A : Algebra E) : Hom A A :=
  ⟨fun a => a,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem prod (d : Axis) {x y : A.hom} (e : A.fits d x y) :
    F.app (A.prod d x y) = B.prod d (F.app x) (F.app y) := by
  cases d
  · exact F.tensor _ _
  exact F.seq _ _ (e rfl)

end Hom
end Algebra

abbrev Assignment.hom {M : Algebra P.Edge} (F : Assignment P M) : Algebra.Hom (free P) M :=
  ⟨F.value,F.extends_value.source,F.extends_value.target,F.extends_value.unit,
    F.extends_value.seq,F.extends_value.tensor⟩

noncomputable abbrev Fill.hom {A B : Signature E} (F : Fill A B) : Algebra.Hom (free A.rules) (free B.rules) :=
  F.assign.hom

namespace Algebra.Hom
variable {M : Algebra P.Edge} (F G : Hom (free P) M)

def boxes : Assignment P M where
  gen b := F.app (Cell.box P b)
  src b := (F.src _).trans (Path.src_box P b)
  dst b := (F.dst _).trans (Path.dst_box P b)

theorem extension : Extends F.boxes F.app :=
  ⟨F.src,F.dst,F.unit,F.seq,F.tensor,fun _ => rfl⟩

theorem on_boxes (h : ∀ i, F.app (Cell.box P i) = G.app (Cell.box P i)) (x : Cell P) :
    F.app x = G.app x := by
  have t : Extends F.boxes G.app := ⟨G.src,G.dst,G.unit,G.seq,G.tensor,fun i => (h i).symm⟩
  exact congrFun (F.extension.unique.trans t.unique.symm) x

theorem map_product {d : Axis} {x y : Cell P} (h : d.Fits x y) :
    F.app (d.prod x y) = M.prod d (F.app x) (F.app y) := by
  cases d
  · exact F.tensor _ _
  exact F.seq _ _ h

end Algebra.Hom

theorem Fill.box {A B : Signature E} (F : Fill A B) (a : A.Box) :
    F.act (Cell.box _ a) = Cell.ofPath (F.insert a) := F.assign.extends_value.box _

theorem Algebra.free_product (d : Axis) (x y : Cell P) : (free P).prod d x y = d.prod x y := by
  cases d <;> rfl

end WeakUnits.Rewriting
