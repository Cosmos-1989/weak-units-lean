module
public import WeakUnits.RecognizedComponents
public import WeakUnits.NativeRecognition

@[expose] public section

/-! # Reading the composition and identity classes of a labelled diagram -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {N : System A.next (site n)} {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {x y z : A.X a}
open Labels.Joint (individual edge)

open Slice Outer.Action
open Labels.Joint (triangle)
variable {D : FamilyOf N} (c : ∀ a, CompleteSegal (T a))
    (r : Assembly.stable D (individual p))

include c in
theorem hom_complete (b : A.Ends) : CompleteSegal (room b (p b.wall)) :=
  Labels.complete _ _ (c _)

include c r

theorem hom_presents (b : A.Ends) : Assembly.Realized (D b) (individual p b) :=
  (Assembly.realizes D _ r (hom_complete p c)).1 b

theorem arrow_onto (x y : A.X a) (g : (Outer.arr (C := theta n) (T a)).obj 0)
    (u : (Outer.dom _).app g = point (p a) x) (v : (Outer.cod _).app g = point (p a) y) :
    ∃ s : Cells.Hom (atoms N) x y, Outer.Same (C := theta n) (W := site n) (X := T a)
      (Boundary.closed (site (n+1)) _) (edge p s).val g := by
  let t : Vertex (C := theta n) (T a) (point (p a) x) (point (p a) y) :=
    ⟨g,u.trans ((ob _).constant_zero _).symm,v.trans ((ob _).constant_zero _).symm⟩
  obtain ⟨s,e⟩ := onto (individual p) D (hom_presents p c r (bd x y)) t
  exact ⟨s,rel_of_equal (u := edge p s) (v := t) e⟩

def compare (a : B) :
    Outer.Comparison (C := theta n) (W := site n) (X := T a)
      (Boundary.closed (site (n+1)) _) (localLayer (atoms N) a) ⟨d,h⟩ rfl where
  point := fun {_} x => point (p a) x
  label := fun {b} t => (cell ((projection A a).next.map b) (p a) (R := (theta n).pt) t 0).val
  source := fun {_ x y} t => vertex_src (edge p (a := a) (x := x) (y := y) t)
  target := fun {_ x y} t => vertex_dst (edge p (a := a) (x := x) (y := y) t)
  triangles := fun {_ x y z} => triangle p (a := a) (x := x) (y := y) (z := z)
  onto := fun {_} => arrow_onto p c r (a := a)

theorem detects (a : B) : (compare p c r a).Detects (restriction a (ClassOf D)) := by
  intro b s t
  let e := (projection A a).next.map b
  exact (classes (individual p) D (hom_presents p c r e) s t).trans
    (rel_iff (u := cell e (p a) (R := (theta n).pt) s 0)
      (v := cell e (p a) (R := (theta n).pt) t 0)
      (Boundary.Good.endpoints (S := Support.thetaSystem n)
        (Boundary.good (c a).fibrant (site (n+1))) (theta n).pt)).symm

omit r in
theorem regular (a : B) : Outer.Regular (C := theta n) (W := site n) (X := T a)
    (Boundary.closed (site (n+1)) _) :=
  Outer.regular (S := Support.thetaSystem n) (Boundary.good (c a).fibrant (site (n+1)))
    (Outer.Total.first (c a).complete)

theorem is_unit (v : Cells.Hom (atoms N) x x) :
    Acts (atoms N) ⟨d,h⟩ rfl (ClassOf D) v ↔
      Outer.Same (C := theta n) (W := site n) (X := T a)
        (Boundary.closed (site (n+1)) _) (edge p v).val ((Outer.one _).app (point (p a) x)) :=
  (compare p c r a).acts (regular (T := T) c a).binary (detects p c r a) (a := ()) x v

end
end WeakUnits.Cells.Native.Recognition
