module
public import WeakUnits.BarContraction

@[expose] public section

/-! # The last-vertex simplicial replacement of a contravariant diagram of simplicial sets -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

structure Diagram (J : Category.{0,0}) where
  obj : J.Obj → Simp
  res : ∀ {a b}, J.Hom a b → Map (obj b) (obj a)
  unit : ∀ {a n} (t : (obj a).obj n), (res (J.one a)).app t = t
  comp : ∀ {a b c n} (f : J.Hom a b) (g : J.Hom b c) (t : (obj c).obj n),
    (res f).app ((res g).app t) = (res (J.mul f g)).app t

namespace Diagram
variable (P : Diagram J)

structure Point (n : Nat) where
  idx : J.Obj
  val : (P.obj idx).obj n

def Arr (t s : P.Point n) := {f : J.Hom t.idx s.idx // (P.res f).app s.val = t.val}

def elements (n : Nat) : Category.{0,0} where
  Obj := P.Point n
  Hom := P.Arr
  one t := ⟨J.one t.idx,P.unit _⟩
  mul f g := ⟨J.mul f.val g.val,(P.comp _ _ _).symm.trans
    ((congrArg (P.res f.val).app g.property).trans f.property)⟩
  left f := Subtype.ext (J.left f.val)
  right f := Subtype.ext (J.right f.val)
  assoc f g h := Subtype.ext (J.assoc f.val g.val h.val)

def operator (u : Arrow m n) : Fun (P.elements n) (P.elements m) where
  obj t := ⟨t.idx,(P.obj t.idx).act u t.val⟩
  map := by
    intro s t f
    exact ⟨f.val,((P.res f.val).natural u t.val).trans (congrArg _ f.property)⟩
  one _ := Subtype.ext rfl
  mul _ _ := Subtype.ext rfl

theorem across {a b c d : P.Point n} (u : a = c) (v : b = d)
    (f : P.Arr a b) (g : P.Arr c d) (e : HEq f.val g.val) : HEq f g := by
  subst c d
  exact heq_of_eq (Subtype.ext (eq_of_heq e))

def replacement : System where
  cat := P.elements
  act := P.operator
  unit := by
    intro n
    have t (a : P.Point n) : (P.operator (Arrow.ident n)).obj a = a :=
      congrArg (Point.mk a.idx) ((P.obj a.idx).ident a.val)
    exact fun_ext t (fun a b f => P.across (t a) (t b) _ _ HEq.rfl)
  comp := by
    intro k m n u v
    have t (a : P.Point n) :
        (P.operator u).obj ((P.operator v).obj a) = (P.operator (u.comp v)).obj a :=
      congrArg (Point.mk a.idx) ((P.obj a.idx).comp u v a.val)
    exact fun_ext t (fun a b f => P.across (t a) (t b) _ _ HEq.rfl)

/-- Diagonal of the nerve of the degreewise categories of elements.
Each horizontal string carries a simplex at its last vertex. -/
def hocolim := P.replacement.diag

end Diagram
end WeakUnits.Bar
