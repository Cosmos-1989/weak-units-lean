module
public import WeakUnits.LiteralFaces
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # The comparison to the strict nerve on the specified underlying cells -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
open Collapse
variable {n : Nat} {N M L : SetPre (theta n)} {T U V : Pre (theta (n+1))}
   (a : Transform N.const (T.pull (Reduction.top n).i))

def quotient : Transform (assigned a) (nerve a).const :=
  (assigned a).toPi.thenMap (read (table a)).inv.const

theorem quotient_eq (x : (theta (n+1)).Obj) {k} (t : ((assigned a).obj x).obj k) :
    ((quotient a).val x).app t = (table a x).write (((assigned a).toPi.val x).app t) := rfl

theorem quotient_top (p : TopPair N) (t : (TopPair.stratum a p).obj 0) :
    ((quotient a).val _).app ((TopPair.includeAt a p).app t) =
      pack a ⟨p,(TopPair.stratum a p).cls t⟩ := by
  apply Function.LeftInverse.injective (table a (topGlobe (n+1)).obj).back
  exact ((table a (topGlobe (n+1)).obj).restore _).trans
    (((TopPair.total a).quotient_zero _).trans
      ((TopPair.class_value a p ((TopPair.stratum a p).cls t)).trans
        (send_read (above a).symm ⟨p,(TopPair.stratum a p).cls t⟩).symm))

theorem trivial (s : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T)
    (x : (theta (n+1)).Obj) : Pasting.TrivialFibration ((quotient a).val x) := by
  let e : Pasting.SimpIso ((assigned a).pi.const.obj x) ((nerve a).const.obj x) :=
    ⟨((read (table a)).inv.const.val x),((read (table a)).to.const.val x),
      fun _ => (table a x).restore _,fun _ => (table a x).back _⟩
  intro Z V W i
  exact Pasting.TrivialFibration.seq ((assigned_boundary a s.strict f k).weak x) e.trivial i

end
end WeakUnits.Theta.Literal
