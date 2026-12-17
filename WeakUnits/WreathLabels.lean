module
public import WeakUnits.ChainBuilder
public import WeakUnits.Site

@[expose] public section

/-! # Categories in set-valued presheaves with constant objects

The nerve at a wreath shape has a vertex at every outer point and a
compatible label for each column. At any one test shape, pulling back
the columns gives a path in an ordinary category.
-/
namespace WeakUnits.Interval
open Theta Theta.Site
variable {S : Cat}

structure Enriched (S : Cat) where
  connected : ∀ x y, Nonempty (S.hom x y)
  Obj : Type
  hom : SetPre S
  src : ∀ {x}, hom.obj x → Obj
  dst : ∀ {x}, hom.obj x → Obj
  unit : ∀ {x}, Obj → hom.obj x
  mul : ∀ {x}, hom.obj x → hom.obj x → hom.obj x
  src_unit : ∀ {x} o, src (unit (x := x) o) = o
  dst_unit : ∀ {x} o, dst (unit (x := x) o) = o
  source : ∀ {x} {a b : hom.obj x}, dst a = src b → src (mul a b) = src a
  target : ∀ {x} {a b : hom.obj x}, dst a = src b → dst (mul a b) = dst b
  left : ∀ {x} (a : hom.obj x), mul (unit (src a)) a = a
  right : ∀ {x} (a : hom.obj x), mul a (unit (dst a)) = a
  assoc : ∀ {x} {a b c : hom.obj x}, dst a = src b → dst b = src c →
    mul (mul a b) c = mul a (mul b c)
  domain : ∀ {x y} (f : S.hom x y) a, src (hom.res f a) = src a
  codomain : ∀ {x y} (f : S.hom x y) a, dst (hom.res f a) = dst a
  id_res : ∀ {x y} (f : S.hom x y) o, hom.res f (unit o) = unit o
  mul_res : ∀ {x y} (f : S.hom x y) a b, dst a = src b →
    hom.res f (mul a b) = mul (hom.res f a) (hom.res f b)

namespace Enriched
variable (A : Enriched S)

def cat (x) : Category (A.hom.obj x) :=
  ⟨A.Obj,A.src,A.dst,A.unit,A.mul,A.src_unit,A.dst_unit,A.source,A.target,A.left,A.right,A.assoc⟩

structure Panel (X : Shape S) where
  obj : ∀ i, i ≤ X.len → A.Obj
  col : ∀ i, A.hom.obj (X.slot i)
  src : ∀ i, A.src (col i) = obj i.val (Nat.le_of_lt i.isLt)
  dst : ∀ i, A.dst (col i) = obj (i.val+1) i.isLt

abbrev Pick (x : S.Obj) (X : Shape S) := ∀ j, S.hom x (X.slot j)

namespace Panel
variable {A} {X Y : Shape S} {x y : S.Obj} (p : A.Panel X)

theorem ext {p q : A.Panel X} (v : ∀ i h, p.obj i h = q.obj i h)
    (c : ∀ i, p.col i = q.col i) : p = q := by
  cases p
  cases q
  cases funext fun i => funext (v i)
  cases funext c
  rfl

def spokes (f : Pick x X) : Chain.Spokes (A.cat x) X.len where
  obj := p.obj
  arr j := A.hom.res (f j) (p.col j)
  src j := (A.domain _ _).trans (p.src j)
  dst j := (A.codomain _ _).trans (p.dst j)

noncomputable def along (f : Pick x X) := (p.spokes f).build

theorem edge (f : Pick x X) (i) : (p.along f).edge i = A.hom.res (f i) (p.col i) :=
  (p.spokes f).build_edge _

theorem vertex (f : Pick x X) (i h) : (p.along f).vertex i h = p.obj i h :=
  (p.spokes f).build_vertex _ _

theorem source (f : Pick x X) (i j h k) :
    A.src ((p.along f).part i j h k) = p.obj i (Nat.le_trans h k) :=
  ((p.along f).source _ _ _ _).trans (p.vertex _ _ _)

theorem target (f : Pick x X) (i j h k) :
    A.dst ((p.along f).part i j h k) = p.obj j k :=
  ((p.along f).target _ _ _ _).trans (p.vertex _ _ _)

theorem part_res (f : Pick y X) (g : S.hom x y) {i j a b} :
    A.hom.res g ((p.along f).part i j a b) =
      (p.along (fun k => S.mul g (f k))).part i j a b := by
  induction a with
  | refl =>
    rw [Chain.vertices,Chain.vertices,p.vertex,p.vertex]
    exact A.id_res _ _
  | @step j h ih =>
    have e := (p.along f).join i j (j+1) h (Nat.le_succ _) b
    have r := (p.along (fun k => S.mul g (f k))).join i j (j+1) h (Nat.le_succ _) b
    rw [← e.2,← r.2]
    change A.hom.res g (A.mul _ ((p.along f).edge ⟨j,b⟩)) =
      A.mul _ ((p.along (fun k => S.mul g (f k))).edge ⟨j,b⟩)
    rw [A.mul_res g,ih,p.edge,p.edge,A.hom.comp]
    exact e.1

theorem along_eq {f t : Pick x X} {i j a b}
    (e : ∀ k : Fin X.len, i ≤ k.val → k.val < j → f k = t k) :
    (p.along f).part i j a b = (p.along t).part i j a b := by
  apply Chain.part_eq ((p.vertex _ _ _).trans (p.vertex _ _ _).symm)
  intro k u v
  rw [p.edge,p.edge,e k u v]

end Panel
end Enriched
end WeakUnits.Interval
