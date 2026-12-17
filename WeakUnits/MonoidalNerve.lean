module
public import WeakUnits.PositivePanels

@[expose] public section

/-! # Pointwise tensor of wreath labels -/
namespace WeakUnits.Interval.Enriched
open Theta Pasting
variable {S : Cat} {A : Enriched S}

/-- Only the binary tensor is additional data. Its unit on arrows
is determined by the unit on objects. -/
structure Monoidal (A : Enriched S) where
  paths : ∀ X Y : Shape S, Nonempty (Hom X Y)
  one : A.Obj
  obj : A.Obj → A.Obj → A.Obj
  arr : ∀ {x}, A.hom.obj x → A.hom.obj x → A.hom.obj x
  src : ∀ {x} (a b : A.hom.obj x), A.src (arr a b) = obj (A.src a) (A.src b)
  dst : ∀ {x} (a b : A.hom.obj x), A.dst (arr a b) = obj (A.dst a) (A.dst b)
  unit : ∀ {x} o u, arr (x := x) (A.unit o) (A.unit u) = A.unit (obj o u)
  natural : ∀ {x y} (f : S.hom x y) a b,
    A.hom.res f (arr a b) = arr (A.hom.res f a) (A.hom.res f b)
  mul : ∀ {x} {a b c d : A.hom.obj x}, A.dst a = A.src b → A.dst c = A.src d →
    arr (A.mul a b) (A.mul c d) = A.mul (arr a c) (arr b d)
  unleft : ∀ o, obj one o = o
  unright : ∀ o, obj o one = o
  unassoc : ∀ o p q, obj (obj o p) q = obj o (obj p q)
  left : ∀ {x} (a : A.hom.obj x), arr (A.unit one) a = a
  right : ∀ {x} (a : A.hom.obj x), arr a (A.unit one) = a
  assoc : ∀ {x} (a b c : A.hom.obj x), arr (arr a b) c = arr a (arr b c)

namespace Monoidal
variable (T : Monoidal A) {X Y : Shape S} {x : S.Obj}

def nil (X : Shape S) : A.Panel X where
  obj _ _ := T.one
  col _ := A.unit T.one
  src _ := A.src_unit _
  dst _ := A.dst_unit _

def tensor (p q : A.Panel X) : A.Panel X where
  obj i hi := T.obj (p.obj i hi) (q.obj i hi)
  col i := T.arr (p.col i) (q.col i)
  src i := by rw [T.src,p.src,q.src]
  dst i := by rw [T.dst,p.dst,q.dst]

theorem tensor_part (p q : A.Panel X) (v : Pick x X) (i j a b) :
    ((T.tensor p q).along v).part i j a b =
      T.arr ((p.along v).part i j a b) ((q.along v).part i j a b) := by
  induction a with
  | refl =>
    rw [Chain.vertices,Chain.vertices,Chain.vertices,Panel.vertex,Panel.vertex,Panel.vertex]
    exact (T.unit _ _).symm
  | @step j h ih =>
    have s := ((T.tensor p q).along v).join _ j (j+1) h (Nat.le_succ _) b
    have t := (p.along v).join _ j (j+1) h (Nat.le_succ _) b
    have r := (q.along v).join _ j (j+1) h (Nat.le_succ _) b
    rw [← s.2,← t.2,← r.2]
    refine Eq.trans ?_ (T.mul t.1 r.1).symm
    change A.mul _ (((T.tensor p q).along v).edge ⟨j,b⟩) =
      A.mul _ (T.arr ((p.along v).edge ⟨j,b⟩) ((q.along v).edge ⟨j,b⟩))
    rw [ih,Panel.edge,Panel.edge,Panel.edge]
    exact congrArg (A.mul _) (T.natural _ _ _)

theorem nil_part (v : Pick x X) (i j a b) :
    ((T.nil X).along v).part i j a b = A.unit T.one := by
  induction a with
  | refl => rw [Chain.vertices,Panel.vertex]; rfl
  | @step j h ih =>
    have s := ((T.nil X).along v).join _ j (j+1) h (Nat.le_succ _) b
    rw [← s.2,ih]
    change A.mul (A.unit T.one) (((T.nil X).along v).edge ⟨j,b⟩) = _
    rw [Panel.edge]
    change A.mul (A.unit T.one) (A.hom.res _ (A.unit T.one)) = _
    rw [A.id_res]
    simpa only [A.src_unit] using A.left (x := x) (A.unit T.one)

theorem nil_res (f : Hom X Y) : (T.nil Y).res f = T.nil X :=
  Panel.ext (fun _ _ => rfl) (fun i => T.nil_part (A.pick f i) _ _ _ _)

theorem tensor_res (f : Hom X Y) (p q : A.Panel Y) :
    (T.tensor p q).res f = T.tensor (p.res f) (q.res f) :=
  Panel.ext (fun _ _ => rfl) (fun i => T.tensor_part p q (A.pick f i) _ _ _ _)

noncomputable def outside : Enriched (wreath S) where
  connected := T.paths
  Obj := Unit
  hom := A.nerve
  src _ := ()
  dst _ := ()
  unit _ := T.nil _
  mul := T.tensor
  src_unit _ := rfl
  dst_unit _ := rfl
  source _ := rfl
  target _ := rfl
  left _ := Panel.ext (fun _ _ => T.unleft _) (fun _ => T.left _)
  right _ := Panel.ext (fun _ _ => T.unright _) (fun _ => T.right _)
  assoc _ _ := Panel.ext (fun _ _ => T.unassoc _ _ _) (fun _ => T.assoc _ _ _)
  domain _ _ := rfl
  codomain _ _ := rfl
  id_res f _ := T.nil_res f
  mul_res f p q _ := T.tensor_res f p q

end Monoidal
end WeakUnits.Interval.Enriched
