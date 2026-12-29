module
public import Geometry.ExactGlobeFaces

@[expose] public section

/-! # The projection from the chosen pullback to the nerve with prescribed carriers -/

namespace WeakUnits.Geometry.Sites.Skeleton.Exact
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))
open Prescribed (apex piece classify onComponents globe)

def projection : apex a ⟶ simplicial (nerve a).const :=
  quotient (apex a) ≫ transform (Literal.read (table a)).inv.const

theorem trivial (s : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T)
    (x) : Small.Trivial ((projection a).app x) := by
  let i := Literal.read (table a)
  let e : Pasting.SimpIso ((Prescribed.nerve a).const.obj x.unop) ((nerve a).const.obj x.unop) :=
    ⟨(i.inv.const.val x.unop),(i.to.const.val x.unop),
      fun _ => (table a _).restore _,fun _ => (table a _).back _⟩
  have h : Pasting.TrivialFibration (extract ((quotient (apex a)).app x)) :=
    fun {_ _ _} u => (Small.trivial_iff _).mp
      (quotient_trivial (Prescribed.objectwise a s.strict f k) x) u
  apply (Small.trivial_iff _).mpr
  intro Z V W u
  exact Pasting.TrivialFibration.seq h e.trivial u

theorem weak (s : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    pointwise _ (projection a) :=
  fun x => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Pasting.HEquiv.of_trivial ((Small.trivial_iff _).mp (trivial a s f k x))))

theorem vertex (p : TopPair N) (u : (piece a p) _⦋0⦌) :
    ((projection a).app (globe n)).app (op ⦋0⦌)
      ((Prescribed.injection a p).app (op ⦋0⦌) u) =
      pack a ⟨p,π₀.mk u⟩ := by
  change (table a (topGlobe (n+1)).obj).write
    (((quotient (apex a)).app (globe n)).app (op ⦋0⦌) _) = _
  apply Function.LeftInverse.injective (table a (topGlobe (n+1)).obj).back
  refine ((table a _).restore _).trans ?_
  erw [quotient_at,Small.projection_vertex]
  exact (Prescribed.classify_mk a p u).symm.trans
    (Literal.send_read (topEq a).symm ⟨p,π₀.mk u⟩).symm

end
end WeakUnits.Geometry.Sites.Skeleton.Exact
