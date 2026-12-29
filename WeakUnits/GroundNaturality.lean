module
public import WeakUnits.GroundPresentation

@[expose] public section

/-! # Strict naturality of the projection onto discrete values -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
noncomputable section
variable {B C : Type} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
namespace Tower

variable {U : Tower w S 0} {V : Tower w T 0} {f : FaceMap S T}
    {p : Strict f U V} {I J : Type}

def onGround (g : I → J) : Transform (ground I) (ground J) :=
  ⟨fun _ => Pasting.onDiscrete g,fun _ _ => rfl⟩

theorem discrete_cancel {A B : Pasting.Simp} {f : Pasting.Map A B}
    (d : Pasting.HEquiv f) {u v : Pasting.Map B (Pasting.discrete I)}
    (h : f.thenMap u = f.thenMap v) : u = v := by
  have w (z : B.obj 0) : u.app z = v.app z := by
    obtain ⟨x,e⟩ := d.onto z
    have p : u.app (f.app x) = v.app (f.app x) :=
      congrArg (fun k => Pasting.Map.app k (m := 0) x) h
    exact (u.connected (Quotient.exact e)).symm.trans
      (p.trans (v.connected (Quotient.exact e)))
  exact Pasting.Map.ext fun x => (u.natural (Pasting.Arrow.pick 0) x).symm.trans
    ((w _).trans (v.natural (Pasting.Arrow.pick 0) x))

theorem ground_ext (a : B) {x y : Transform (U.real a) (ground I)}
    (e : (U.label a).seq (arrow (site 0) x) = (U.label a).seq (arrow (site 0) y)) :
    x = y := by
  apply Transform.ext
  intro t m z
  have r : x.val t = y.val t := discrete_cancel (I := I)
    (Labels.ground_equivalence U.marks a t)
    (congrArg (fun u : Mor (U.nerve a) (restrict (site 0) (ground I)) => u.val t) e)
  rw [r]

abbrev onValues (p : Strict f U V) (a : B) : value U.system a → value V.system (f.map a) :=
  (p.onNerve.atShape (theta 0).pt).val a

theorem discrete_natural (e : Strict.Marked p) (a : B) :
    (U.discrete a).compare.thenMap (onGround (onValues p a)) =
      (e.action a).thenMap (V.discrete (f.map a)).compare := by
  apply ground_ext
  change ((U.label a).seq (arrow (site 0) (U.discrete a).compare)).seq
      (arrow (site 0) (onGround (onValues p a))) =
    ((U.label a).seq (arrow (site 0) (e.action a))).seq
      (arrow (site 0) (V.discrete (f.map a)).compare)
  rw [(U.discrete a).agrees,e.natural]
  change _ = (p.onNerve.mor a).seq
    ((V.label (f.map a)).seq (arrow (site 0) (V.discrete (f.map a)).compare))
  rw [(V.discrete (f.map a)).agrees]
  apply Mor.ext
  rintro ⟨⟩ m t
  rfl

end Tower
end
end WeakUnits.Cells.Native
