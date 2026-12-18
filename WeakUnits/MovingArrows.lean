module
public import WeakUnits.SpanIdentity

@[expose] public section

/-! # Changing an input of the composition span along a natural homotopy -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

def byEdge (u : ((hom X a b).obj C.pt).obj 1) (P : Pre C) :
    Transform (P.tensor (simplex 1)) (hom X a b) where
  val x :=
    { app := fun t => ((hom X a b).obj x).act t.2 (((hom X a b).act (C.last x)).app u)
      natural := fun w t => (((hom X a b).obj x).comp w t.2 _).symm }
  natural := by
    intro x y n f t
    let T := hom X a b
    refine Eq.trans ?_ ((T.act f).natural t.2 _).symm
    exact congrArg ((T.obj x).act t.2)
      (((T.comp f _ u).trans (congrArg (fun g => (T.act g).app u) (C.unique _))).symm)

theorem evaluate {u : ((hom X a b).obj C.pt).obj 1} {v : Vertex X a b}
    (P : Pre C) {i} (e : atEnd u i = v) :
    (time P i).thenMap (byEdge u P) = byVertex v P := by
  subst v
  apply Transform.ext
  intro x n _
  let T := hom X a b
  exact (Pasting.Arc.pull_end ((T.act _).app u) i n).symm.trans
    (congrArg (fun v => (T.obj x).constant v n) (Pasting.Arc.natural _ _ _).symm)

variable {a b : (ob X).obj 0}

theorem moves {f : Transform (hom X a b) (hom X a c)} {g : Transform (hom X a b) (hom X c b)}
    {l : Transform (hom X a b) (hom X a c)} {r : Transform (hom X a b) (hom X c b)}
    (h : A.Good S.wreathSystem)
    (F : Transform ((hom X a b).tensor (simplex 1)) (hom X a c))
    (G : Transform ((hom X a b).tensor (simplex 1)) (hom X c b))
    (u : (time (hom X a b) 0).thenMap F = f) (v : (time (hom X a b) 0).thenMap G = g)
    (w : (time (hom X a b) 1).thenMap F = l) (z : (time (hom X a b) 1).thenMap G = r)
    (s : Transform (hom X a b) (composites l r)) (e : s.thenMap (base l r) = keep (hom X a b))
    (k : s.thenMap (output l r) = keep (hom X a b)) : IsIdentity (base f g) (output f g) := by
  subst f g l r
  exact ⟨base_equiv _ _ h,composites F G,(base F G).thenMap (first (hom X a b)),output F G,
    precompose F G (time (hom X a b) 0),s.thenMap (precompose F G (time (hom X a b) 1)),
    (base_equiv F G h).comp (projection (hom X a b)),rfl,rfl,e,k⟩

theorem translate_left (h : A.Good S.wreathSystem) {u : ((hom X a a).obj C.pt).obj 1}
    {v : Vertex X a a} (l : atEnd u 0 = v) (r : atEnd u 1 = unit a) (b : (ob X).obj 0) :
    IsIdentity (base (left v b) (keep (hom X a b))) (output (left v b) (keep (hom X a b))) :=
  moves h (byEdge u (hom X a b)) (first (hom X a b)) (evaluate _ l) rfl (evaluate _ r) rfl
    (repeatSource a b) rfl (repeatSource_id a b)

theorem translate_right (h : A.Good S.wreathSystem) {u : ((hom X b b).obj C.pt).obj 1}
    {v : Vertex X b b} (l : atEnd u 0 = v) (r : atEnd u 1 = unit b) (a : (ob X).obj 0) :
    IsIdentity (base (keep (hom X a b)) (right a v)) (output (keep (hom X a b)) (right a v)) :=
  moves h (first (hom X a b)) (byEdge u (hom X a b)) rfl (evaluate _ l) rfl (evaluate _ r)
    (repeatTarget a b) rfl (repeatTarget_id a b)
end Action
end
end Outer

end Positive
end WeakUnits.Theta
