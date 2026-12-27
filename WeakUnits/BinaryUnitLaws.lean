module
public import WeakUnits.HorizontalUnitChart

@[expose] public section

/-! # Horizontal stability and vertical action of units in the evaluated pure nerve -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
open PureSite.Binary
namespace Chart
variable {G : U.Ends → Type} {x y z : Tile G}

open Pasting.Arc (atEnd Joins Rel)
open Binary.CollapseMap (twoDisk)
variable {X : Pre (theta 2)} {Y : Pre (siteCat 2)}
    (q : Presents X Y) (v : Comparison.Scene G Y 0)

def IsUnit (x : Tile G) := x.src = x.tgt ∧ Fold.Identity twoDisk q (eval v x)
def Equivalent (x y : Tile G) := Rel (evaluate Y Comparison.boundary) (eval v x) (eval v y)

theorem takes_unit (u : IsUnit q v x) (l : y.src = y.tgt) (r : Equivalent v x y) :
    IsUnit q v y := by
  have z : Rel (Fold.projection twoDisk Y) (eval v x) (eval v y) := by
    unfold Equivalent Comparison.boundary at r
    rw [top_boundary] at r
    exact r
  exact ⟨l,Fold.Identity.change twoDisk q u.2 z⟩

variable (k : InjectiveFibrant X) (h : SegalFibrant (system 2) Y)
include k h

theorem across (p : H x y z) (u : IsUnit q v x) (l : IsUnit q v y) : IsUnit q v z := by
  obtain ⟨r,t,m⟩ := horizontal_chart p u.1 l.1
  refine ⟨?_,?_⟩
  · have s := p.horizontal.1
    rw [u.1,l.1] at s
    exact s.unique p.horizontal.2
  rw [← r.total v]
  apply flatten.total_unit q k h (projected v _ m) _ (flat_drops _)
  intro j
  refine .inr ⟨flat_drops _,?_⟩
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  · exact (congrArg (Fold.Identity twoDisk q) (r.left v)).mpr u.2
  exact (congrArg (Fold.Identity twoDisk q) (r.right v)).mpr l.2

theorem above (p : Vt x y z) (u : IsUnit q v x) : Equivalent v z y := by
  obtain ⟨r,t,_⟩ := vertical_chart p
  have e := projected v _ (t u.1)
  have m (j) : (merge 0).Input q (v.val r.chart trivial) (eval v y) (port 1 j).val := by
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
    · exact .inr ⟨drop_port 0,(congrArg (Fold.Identity twoDisk q) (r.left v)).mpr u.2⟩
    exact .inl ⟨straight,keep_port (by decide),(r.right v).trans (Y.ident _).symm⟩
  exact (Rel.of_eq (r.total v).symm).trans
    (((merge 0).total_live q k h e m straight (keep_total 0)).trans (.of_eq (Y.ident _)))

theorem below (p : Vt x y z) (u : IsUnit q v y) : Equivalent v z x := by
  obtain ⟨r,_,t⟩ := vertical_chart p
  have e := projected v _ (t u.1)
  have m (j) : (merge 1).Input q (v.val r.chart trivial) (eval v x) (port 1 j).val := by
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
    · exact .inl ⟨straight,keep_port (by decide),(r.left v).trans (Y.ident _).symm⟩
    exact .inr ⟨drop_port 1,(congrArg (Fold.Identity twoDisk q) (r.right v)).mpr u.2⟩
  exact (Rel.of_eq (r.total v).symm).trans
    (((merge 1).total_live q k h e m straight (keep_total 1)).trans (.of_eq (Y.ident _)))

theorem downwards (p : Vt x y z) (u : IsUnit q v x) (l : IsUnit q v y) : IsUnit q v z :=
  takes_unit q v l
    (p.vertical.1.trans (u.1.trans (p.vertical.2.1.trans (l.1.trans p.vertical.2.2.symm))))
    (Pasting.Arc.Rel.symm (above q v k h p u))

end Chart

end
end WeakUnits.Cells.Plane
