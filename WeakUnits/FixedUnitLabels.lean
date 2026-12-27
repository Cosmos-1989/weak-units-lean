module
public import WeakUnits.FibreMotions
public import WeakUnits.FiniteTowerMarks
public import WeakUnits.ProductMarking

@[expose] public section

/-! # Detecting unit labels relative to the two globular faces

The two faces must agree already in the discrete source. The path
to a degeneracy in the target is required to be constant on them.
-/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {M : System S (site n)} {X : Pre (theta n)}
    {N : System A.next (site n)}

def side (D : Disks.Pair n) (t : (M.atShape D.high).X a) (j : Bool) :=
  (M.pull (D.faces.face j) (inert_mem n _ (D.faces.embedded j))).val a t

def Fixed (D : Disks.Pair n) (p : Mor (M.space a) (restrict (site n) X))
    (t : (M.atShape D.high).X a) :=
  ∃ v : (M.atShape D.low).X a, (∀ j, side (M := M) D t j = v) ∧
    Twin.Motion X D.faces.face D.down ((p.val D.low).app v) ((p.val D.high).app t)

theorem Fixed.marked {D : Disks.Pair n} {p : Mor (M.space a) (restrict (site n) X)}
    {t : (M.atShape D.high).X a} (e : Fixed D p t) :
    (X.act D.down).saturation.has ((p.val D.high).app (m := 0) t) := by
  obtain ⟨v,_,u,l,r,_⟩ := e
  apply Pasting.ComponentsOf.image_zero.mpr
  exact ⟨_,(congrArg (X.obj D.high).cls r.symm).trans
    ((Pasting.Arc.same u).symm.trans (congrArg (X.obj D.high).cls l))⟩

theorem bead_inj {b : A.Ends} {x : (theta n).Obj} {s t : (N.atShape x).X b}
    (e : String.bead (N := N) s = String.bead (N := N) t) : s = t := by
  have u : (Sigma.mk b s : Σ b, (N.atShape x).X b) = ⟨b,t⟩ :=
    congrArg (String.readBead N x) e
  exact eq_of_heq (Sigma.mk.inj u).2

variable {b : A.Ends} {Y : Pre (theta (n+1))}
    (D : Disks.Pair n) (p : Mor ((extend h N).space b.wall) (restrict (site (n+1)) Y))
    (t : (N.atShape D.high).X b)

theorem side_bead (h : d < w) (j) :
    side (M := extend h N) (Disks.step D) (String.bead (N := N) t) j =
      String.bead (N := N) (side (M := N) D t j) :=
  String.up h t _ (inert_mem n _ (D.faces.embedded j))

theorem fixed_bead :
    Fixed (Disks.step D) p (String.bead (N := N) t) ↔ Fixed D (inner b p) t := by
  constructor
  · rintro ⟨v,s,m⟩
    have e := (side_bead D t h false).symm.trans (s false)
    subst v
    exact ⟨_,fun j => bead_inj ((side_bead D t h j).symm.trans (s j)),Twin.in_hom.mpr m⟩
  rintro ⟨v,s,m⟩
  exact ⟨String.bead (N := N) v,fun j => (side_bead D t h j).trans
    (congrArg (String.bead (N := N)) (s j)), Twin.in_hom.mp m⟩

end
end WeakUnits.Cells.Native.Recognition
