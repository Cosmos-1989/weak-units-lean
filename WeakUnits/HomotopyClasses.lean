module
public import WeakUnits.SimplicialHomotopy

@[expose] public section

/-! # Connected components of homotopic maps and homotopy equivalences -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

variable {f g : Map X Y}

theorem Homotopy.same (H : Homotopy f g) (x : X.obj n) :
    Y.quotient.app (f.app x) = Y.quotient.app (g.app x) := by
  let t : PartialMap (Track.line (full X)) Y :=
    ⟨fun z _ => H.run z.1 z.2,fun u z _ => H.natural u z.1 z.2⟩
  rw [← H.start,← H.finish]
  exact (Track.at_start t x trivial (const 1 n)).symm

theorem Homotopic.same (h : Homotopic f g) (x : X.obj n) :
    Y.quotient.app (f.app x) = Y.quotient.app (g.app x) := by
  induction h with
  | step t => exact t.same x
  | symm _ e => exact e.symm
  | trans _ _ a b => exact a.trans b

theorem Homotopic.vertices (h : Homotopic f g) (x : X.obj 0) :
    Y.cls (f.app x) = Y.cls (g.app x) :=
  (Y.quotient_zero _).symm.trans ((h.same x).trans (Y.quotient_zero _))

theorem HEquiv.one (e : HEquiv f) {x y : X.obj 0} (h : Y.cls (f.app x) = Y.cls (f.app y)) :
    X.cls x = X.cls y := by
  obtain ⟨s,t,_⟩ := e
  exact (t.vertices _).symm.trans ((congrArg s.components h).trans (t.vertices _))

theorem HEquiv.onto (e : HEquiv f) (y : Y.obj 0) : ∃ x, Y.cls (f.app x) = Y.cls y := by
  obtain ⟨s,_,t⟩ := e
  exact ⟨s.app y,t.vertices _⟩

end WeakUnits.Pasting
