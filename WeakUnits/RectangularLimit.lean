module
public import WeakUnits.RectangularFaces

@[expose] public section

/-! # Canonical comparison with the homotopy limit over an index slice -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject)
noncomputable section
variable {n : Nat}
namespace Grid
variable {C D : Cat} {W : Wide C} {V : Wide D}

/-- The limit uses coherent cones on all strings in the comma category.
The map acts on a simplex by restricting along its first object. -/
def restriction (F : Index V W) (P : Space W) (x : C.Obj) :
    Pasting.Map (P.obj x) (Slice.diagram F x (P.pull F)).limit where
  app t := Boundary.cone F t
  natural v t := Bar.Cone.ext fun p u => congrArg
    (P.act p.first.arrow p.first.pos).app ((P.obj x).comp u v t)

def Dense (F : Index V W) (P : Space W) := ∀ x, HEquiv (restriction F P x)

theorem dense_iff (F : Index V W) (P : Space W) :
    Dense F P ↔ (Ran.unit F P).Weak := Iff.rfl

def PositiveDensity (G : Grid n) (A : G.Faces) :=
  ∀ P : Space G.ambient, (∀ x, KanObject (P.obj x)) →
    Dense A.balls.root (P.pull A.allFaces) → Dense G.row P

def PureDensity (G : Grid n) (A : G.Faces) :=
  ∀ P : Space (trees n G.ambient).arrows, (∀ x, KanObject (P.obj x)) →
    Dense A.pureBalls (P.pull A.pureFaces) → Dense A.pureRows P

end Grid

end
end WeakUnits.Theta.Positive.PureSite.Direct
