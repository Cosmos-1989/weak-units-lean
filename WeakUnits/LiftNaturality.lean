module
public import WeakUnits.ReconstructCartesianFamily

@[expose] public section

/-! # Naturality of diagonal evaluation and the family of lifts under change of base -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {p : Map E S} {r : Map A B} {q : Transform X (base S)} {t : Transform Y (base B)}

/-- A square of simplicial sets acts on all spaces of sections, including
when its bottom arrow changes the indexing space. -/
def liftMap (f : Map E A) (u : Map S B) (e : f.thenMap r = p.thenMap u) :
    Transform (lifts p) (lifts r) :=
  pullback.lift _ _ ((project p).thenMap (baseMap u)) ((value p).thenMap (boxMap f)) (by
    apply Transform.ext
    intro m n x
    apply Map.ext
    intro j y
    exact (u.natural y.1 x.left).symm.trans
      ((congrArg u.app (congrArg (fun q : ((box S).obj m).obj n => q.app y) x.agree)).trans
        (congrArg (fun g => Map.app g (x.right.app y)) e.symm)))

theorem lift_over (f : Map E A) (u : Map S B) (e : f.thenMap r = p.thenMap u) :
    (liftMap f u e).thenMap (project r) = (project p).thenMap (baseMap u) := rfl

theorem eval_natural (f : Map E A) (u : Map S B) (e : f.thenMap r = p.thenMap u) :
    (diagMap (liftMap f u e)).thenMap (eval r) = (eval p).thenMap f := rfl

theorem total_over (a : Transform X Y) (u : Map S B)
    (e : a.thenMap t = q.thenMap (baseMap u)) :
    (diagMap a).thenMap (total t) = (total q).thenMap u :=
  congrArg diagMap e

theorem unit_natural (a : Transform X Y) (u : Map S B)
    (e : a.thenMap t = q.thenMap (baseMap u)) :
    a.thenMap (unit t) = (unit q).thenMap (liftMap _ _ (total_over a u e)) := by
  apply Transform.ext
  intro m n x
  exact Pair.ext (SmallObject.apply_eq e x) (Map.ext fun y => (read_map a y.1 y.2 x).symm)

theorem second_triangle (p : Map E S) :
    (unit (project p)).thenMap (liftMap (eval p) (identity S) (eval_over p)) =
      Transform.id (lifts p) :=
  pullback.joint _ _ rfl (other_triangle p)

end Total
end
end WeakUnits.Theta.Bisimplex
