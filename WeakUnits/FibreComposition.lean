module
public import WeakUnits.FibreArrows

@[expose] public section

/-! # Composition on hom models via every parameter object -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
noncomputable section
namespace Homs
variable {C : Type} {n e v : Nat} {T : Signature C e v} {L : Layer T}
    {V : Tower v L.next n} {j : e < v} {a : C} {x y z l : L.X a}
    (r : (Tower.step j L V).Recursive) (b : e+1+n ≤ v) {X Y : Model n}
abbrev H (r : (Tower.step j L V).Recursive) (b : e+1+n ≤ v) (x y : L.X a) : Model n :=
  model V r.tail b (bd x y)

def times (r : (Tower.step j L V).Recursive)
    (p : Label X V (bd x y)) (q : Label X V (bd y z)) : Label X V (bd x z) where
  map := {
    val := fun t => ⟨fun s => (V.system.atShape t).op (high j x y z)
      ((p.map.val t).app (m := 0) s) ((q.map.val t).app (m := 0) s),fun _ _ => rfl⟩
    natural := by
      intro t u k g h s
      exact (String.pairEq ((V.system.atShape t).op (high j x y z))
        (p.map.natural (n := 0) g h s) (q.map.natural (n := 0) g h s)).trans
          ((V.system.pull g h).mult (high j x y z) _ _).symm }
  keep i t w := r.admits.closed a i _ _ (p.keep i t w) (q.keep i t w)

def compose (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z)) : Arrow X (H r b x z) :=
  lift r.tail b (times r (view p) (view q))

theorem value (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z)) :
    view (compose r b p q) = times r (view p) (view q) := view_lift _ _ _

theorem natural (u : Arrow Y X) (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z)) :
    u.seq (compose r b p q) = compose r b (u.seq p) (u.seq q) := by
  apply view_inj
  refine (view_seq u _).trans (Eq.trans ?_ (value r b (u.seq p) (u.seq q)).symm)
  rw [value,view_seq,view_seq]
  rfl

theorem assoc (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z)) (s : Arrow X (H r b z l)) :
    compose r b (compose r b p q) s = compose r b p (compose r b q s) := by
  apply view_inj
  rw [value,value,value,value]
  apply Marking.Hom.ext
  exact Mor.ext fun t _ u => (V.system.atShape t).laws.1
    (high j x y z) (high j x z l) (high j y z l) (high j x y l)
    (((view p).map.val t).app (m := 0) u) (((view q).map.val t).app (m := 0) u)
    (((view s).map.val t).app (m := 0) u)

end Homs
end
end WeakUnits.Cells.Native.Shift
