module
public import WeakUnits.VisibleUnits

@[expose] public section

/-! # Recognition identifies the weak units with the identity components in the actual hom fibres -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
variable {V : Tower w A.next n} {X : B → Pre (theta (n+1))}
open Labels (point atoms)
open Labels.Joint (edge individual)

theorem model_rooms (q : Family (.step h A V) X) (k : ∀ a, Theta.Direct.Models (X a))
    (b : A.Ends) : Theta.Direct.Models (rooms q b) := by
  have c : Outer.CompleteSegal (rooms q b) := hom_complete q (fun a => complete (k a)) b
  have j := (Theta.Direct.complete_iff _).mpr c
  exact ⟨j.1,j.2,(Theta.Direct.top_iff c).mpr
    ((top (k b.wall)).homs (complete (k _)) _ _)⟩

variable (q : Family (.step h A V) X) (k : ∀ a, Theta.Direct.Models (X a))
    (s : Tests V (Y := rooms q) (individual q))

include k s

theorem identity_iff {a} (x : A.X a) (v : (atoms V.system).X (bd x x)) :
    Acts (atoms V.system) ⟨d,h⟩ rfl (Labels.ClassOf V.marks) v ↔
      Identity q (individual q) x v := by
  have r := recognize (U := V) (Y := rooms q)
    (fun b => complete (model_rooms q k b)) (fun b => top (model_rooms q k b))
    ((tests_iff _ _).mp s)
  let e := Outer.Action.unit (X := X a) (C := theta n) (point (q a) x)
  have j := (is_unit q (fun b => complete (k b)) r.stable v).trans
    (Outer.Action.rel_iff (u := edge q v) (v := e)
      (Boundary.Good.endpoints (S := Support.thetaSystem n)
        (Boundary.good (complete (k a)).fibrant (site (n+1))) (theta n).pt))
  constructor
  · exact fun b => ⟨e,rfl,connectedBy_iff.mpr (j.mp b)⟩
  rintro ⟨t,p,u⟩
  have y : t = e := Subtype.ext p
  rw [y] at u
  exact j.mpr (connectedBy_iff.mp u)

end
end WeakUnits.Cells.Native.Recognition.Visible
