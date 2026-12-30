module
public import WeakUnits.FibreMultiplication
public import WeakUnits.FibreEquivalences
public import WeakUnits.DefinitionSeven

@[expose] public section

/-! # The hom functors of a strict map preserve composition strictly -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
noncomputable section
namespace Homs
variable {C : Type} {n e v : Nat} {T : Signature C e v} {L : Layer T}
    {V : Tower v L.next n} {j : e < v} {a : C} {x y z l : L.X a}
    (r : (Tower.step j L V).Recursive) (b : e+1+n ≤ v) {X Y : Model n}
variable {D : Type} {R : Signature D e v} {K : Layer R} {W : Tower v K.next n}
    {f : FaceMap T R} {p : Step f L K} {q : Tower.Strict p.next V W}
    (s : (Tower.step j K W).Recursive) (m : q.Marked)
def action (m : q.Marked) (x y : L.X a) :
    Arrow (H r b x y) (H s b (p.val a x) (p.val a y)) :=
  transfer r.tail b s.tail b (Labels.arrowAt m (bd x y))

theorem action_view (u : Arrow X (H r b x y)) :
    view (u.seq (action r b s m x y)) = (view u).seq (Labels.arrowAt m (bd x y)) :=
  apply_transfer r.tail b s.tail b (Labels.arrowAt m (bd x y)) u

theorem commutes (u : Arrow X (H r b x y)) (k : Arrow X (H r b y z)) :
    (compose r b u k).seq (action r b s m x z) =
      compose s b (u.seq (action r b s m x y)) (k.seq (action r b s m y z)) := by
  apply view_inj
  rw [action_view,value,value,action_view,action_view]
  apply Marking.Hom.ext
  apply Mor.ext
  intro t l w
  exact (q.onNerve.atShape t).mult (high j x y z)
    (((view u).map.val t).app (m := 0) w)
    (((view k).map.val t).app (m := 0) w)

theorem square (x y z : L.X a) :
    (multiply r b x y z).seq (action r b s m x z) =
      (Globular.Products.onArrows (action r b s m x y) (action r b s m y z)).seq
        (multiply s b (p.val a x) (p.val a y) (p.val a z)) :=
  (commutes r b s m (Globular.Products.first _ _) (Globular.Products.second _ _)).trans
    (on_pairs s b _ _).symm

theorem dk (x y : L.X a) :
    (action r b s m x y).read.DK ↔ Realization.Pointwise (Tower.Strict.Marked.action m (bd x y)) :=
  transfer_dk r.tail b s.tail b (Labels.arrowAt m (bd x y))

end Homs
end
end WeakUnits.Cells.Native.Shift
