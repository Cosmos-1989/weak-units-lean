module
public import WeakUnits.LiteralSkeleton
public import WeakUnits.CoordinateEquations

@[expose] public section

/-! # Both globe faces, all old restrictions and strict composition at the upper level -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
open Collapse
variable {n : Nat} {N M L : SetPre (theta n)} {T U V : Pre (theta (n+1))}
   (a : Transform N.const (T.pull (Reduction.top n).i))

def pack (t : Cells a) : (nerve a).obj (topGlobe (n+1)).obj :=
  send (above a).symm t

def forget (x : (theta n).Obj) (t : (nerve a).obj ((Reduction.top n).i.obj x)) :
    N.obj x := send (below a x) t

def keep (x : (theta n).Obj) (t : N.obj x) : (nerve a).obj ((Reduction.top n).i.obj x) :=
  send (below a x).symm t

theorem old {x y} (f : (theta n).hom x y) (t : N.obj y) :
    forget a x ((nerve a).res ((Reduction.top n).i.map f) (keep a y t)) = N.res f t :=
  (act_at _ (below a x) (below a y) _ t).trans
    ((congrArg (assignedLower a).inv.app ((assignedLower a).to.natural f t).symm).trans
      ((assignedLower a).left _))

theorem face (p : TopPair N) (d : (TopPair.stratum a p).components) (j : Bool) :
    forget a (topGlobe n).obj ((nerve a).res ((topRim n).face j) (pack a ⟨p,d⟩)) =
      p.side j :=
  (act_at _ (below a _) (above a) _ ⟨p,d⟩).trans
    ((congrArg (assignedLower a).inv.app ((TopPair.realize a p d).property j)).trans
      ((assignedLower a).left _))

theorem strict (s : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    StrictSegal (Support.thetaSystem (n+1)) (nerve a) :=
  fun x => ((assigned_boundary a s.strict f k).strict x).transfer (read (table a)).symm

end
end WeakUnits.Theta.Literal
