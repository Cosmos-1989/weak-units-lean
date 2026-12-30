module
public import WeakUnits.OrderStrings

@[expose] public section

/-! # Restriction of the punctured bar to any family cut out by a subpresheaf -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}
open Bar
open Theta.Attachment (cut)
open Pasting (TrivialFibration SimpIso)
variable (B : Part X) {i j : I.Obj} {T : Pre C}

def coeff (T : Pre C) : Bar.Diagram I.category where
  obj p := (D.pieces B p).const.maps T
  res f := (D.along B f).const.into T
  unit := by
    intro p n a
    apply Transform.ext
    intro x m v
    exact congrArg (fun t => (a.val x).app (t,v.2)) (Subtype.ext
      ((congrArg (C.mul v.1.val) (D.operator_id H p)).trans (C.right _)))
  comp := by
    intro p q r n f g a
    apply Transform.ext
    intro x m v
    exact congrArg (fun t => (a.val x).app (t,v.2))
      (Subtype.ext ((C.assoc v.1.val (D.operator f.down) (D.operator g.down)).trans
        (congrArg (C.mul v.1.val) (D.operator_comp H f.down g.down))))

def fromString (p : Bar.String I.category n) (a : (D.pieces B p.first).obj x) :
    D.Slice B x n := ⟨⟨asPath p,a.val⟩,a.property⟩

def onString (p : Bar.String I.category n) :
    Transform ((D.pieces B p.first).const.tensor (Pasting.simplex n)) (D.sliced H B) where
  val x := ⟨fun t => ((D.sliced H B).obj x).act t.2 (D.fromString B p t.1),
    fun u t => (((D.sliced H B).obj x).comp u t.2 _).symm⟩
  natural f t := ((D.sliced H B).act f |>.natural t.2 (D.fromString B p t.1)).symm

theorem string_res (p : Bar.String I.category n) (u : Arrow m n) :
    ((D.pieces B p.first).const.vary (simplexMap u)).thenMap (D.onString H B p) =
      ((D.along B (p.front u)).const.tensor _).thenMap (D.onString H B (p.res u)) := by
  apply Transform.ext
  intro x k v
  exact (((D.sliced H B).obj x).comp v.2 u (D.fromString B p v.1)).symm

end
end WeakUnits.Theta.Presentation
