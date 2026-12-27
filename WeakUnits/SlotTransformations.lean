module
public import WeakUnits.ChangeDiagram

@[expose] public section

/-! # Applying a natural family of arrows in every slot of a wreath shape -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Thicken
open Collapse.Wreath

variable {C D : Cat} {F G H : Theta.Fun C D}

structure Direction (F G : Theta.Fun C D) where
  val : ∀ x, D.hom (F.obj x) (G.obj x)
  commute : ∀ {x y} (f : C.hom x y), D.mul (F.map f) (val y) = D.mul (val x) (G.map f)

namespace Direction

def lifted (a : Direction F G) (X : Shape C) : Hom (F.onShape X) (G.onShape X) where
  outer := Arrow.ident _
  inner i _ h := (cross_id h) ▸ a.val (X.slot i)

def slots (a : Direction F G) : Direction F.slots G.slots where
  val := lifted a
  commute := by
    intro X Y f
    refine Hom.ext rfl ?_
    intro i j u v
    exact (component (F.onHom f) (a.lifted Y) i j j u (self j) u).trans
      ((a.commute (Hom.inner f i j u)).trans (component (a.lifted X) (G.onHom f) i i j (self i) v v).symm)

theorem split (a : Direction F G) (b : Direction G F) (X : Shape C)
    (e : ∀ i, D.mul (a.val (X.slot i)) (b.val (X.slot i)) = D.unit _) :
    mul (a.lifted X) (b.lifted X) = Theta.unit (F.onShape X) := by
  refine Hom.ext rfl ?_
  intro i j u v
  obtain rfl := cross_id (i := i) (j := j) v
  exact (component (a.lifted X) (b.lifted X) i i i (self i) (self i) u).trans (e i)

theorem equal (a b : Direction F G) (X : Shape C) (e : ∀ i, a.val (X.slot i) = b.val (X.slot i)) :
    a.lifted X = b.lifted X := by
  refine Hom.ext rfl ?_
  intro i j u v
  obtain rfl := cross_id (i := i) (j := j) u
  exact e i

end Direction

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
