module
public import WeakUnits.CartesianLayerLift

@[expose] public section

/-! # The fibre product of strict nonunital four-categories -/
namespace WeakUnits.Cells.BaseChange
open Step (nextMap)
variable {A B C D : Four.{0}} {p : StrictMap A C} {q : StrictMap B C}

/-- Maps into the product must agree on objects and every iterated face.
No choices of degeneracies enter this construction. -/
structure Product (p : StrictMap A C) (q : StrictMap B C) where
  O : Type
  l : O → A.O
  r : O → B.O
  eq : (fun x => p.obj (l x)) = (fun x => q.obj (r x))
  full : ∀ a b, p.obj a = q.obj b → ∃ x, l x = a ∧ r x = b
  joint : ∀ x y, l x = l y → r x = r y → x = y
  one : Square (onObjects l).next (onObjects r).next p.one q.one
  two : Square one.fst.next one.snd.next p.two q.two
  three : Square two.fst.next two.snd.next p.three q.three
  four : Square three.fst.next three.snd.next p.four q.four

def product (p : StrictMap A C) (q : StrictMap B C) : Product p q :=
  let O := {t : A.O × B.O // p.obj t.1 = q.obj t.2}
  let l := fun x : O => x.val.1
  let r := fun x : O => x.val.2
  have e : (fun x => p.obj (l x)) = (fun x => q.obj (r x)) := funext fun x => x.property
  let a := square (onObjects l).next (onObjects r).next p.one q.one
    (congrArg (fun f => (onObjects f).next) e)
  let b := square a.fst.next a.snd.next p.two q.two a.next
  let c := square b.fst.next b.snd.next p.three q.three b.next
  let d := square c.fst.next c.snd.next p.four q.four c.next
  ⟨O,l,r,e,(fun i j h => ⟨⟨(i,j),h⟩,rfl,rfl⟩),
    (fun _ _ x y => Subtype.ext (Prod.ext x y)),a,b,c,d⟩

namespace Product
variable (P : Product p q)

def src : Four := ⟨P.O,P.one.src,P.two.src,P.three.src,P.four.src⟩
def fst : StrictMap P.src A := ⟨P.l,P.one.fst,P.two.fst,P.three.fst,P.four.fst⟩
def snd : StrictMap P.src B := ⟨P.r,P.one.snd,P.two.snd,P.three.snd,P.four.snd⟩

theorem comm : P.fst.seq p = P.snd.seq q :=
  StrictMap.ext P.eq P.one.comm P.two.comm P.three.comm P.four.comm

end Product

end WeakUnits.Cells.BaseChange
