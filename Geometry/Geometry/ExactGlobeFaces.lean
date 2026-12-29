module
public import Geometry.ExactGlobeSum

@[expose] public section

/-! # Faces and changes of labelling on the actual Mathlib component sets -/

namespace WeakUnits.Geometry.Sites.Skeleton.Exact
open CategoryTheory Opposite Limits SSet
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))
open Prescribed (apex piece classify onComponents globe)

theorem lowEq (x : (theta n).Obj) :
    table a ((Reduction.top n).i.obj x) = Literal.ofIso (Prescribed.lower a) x :=
  Literal.oldEntry _ _ _ _ (Literal.embedding n) x

def lower (x : (theta n).Obj) (t : (nerve a).obj ((Reduction.top n).i.obj x)) : N.obj x :=
  Literal.send (lowEq a x) t

def pack (t : Carrier a) : (nerve a).obj (topGlobe (n+1)).obj :=
  Literal.send (topEq a).symm t

theorem face (p : TopPair N) (u : π₀ (piece a p)) (j : Bool) :
    lower a (topGlobe n).obj ((nerve a).res ((topRim n).face j) (pack a ⟨p,u⟩)) =
      p.side j :=
  (Literal.act_at _ (lowEq a _) (topEq a) _ ⟨p,u⟩).trans
    ((congrArg (Prescribed.lower a).inv.app ((classify a p u).property j)).trans
      ((Prescribed.lower a).left _))

def strict (s : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    PresentationByCategory (nerve a) :=
  .recognize _ fun x => (Prescribed.strict a s.strict f k x).transfer
    (Literal.read (table a)).symm

variable (g : NatMap N M) (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b)

def map (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b) :
    NatMap (nerve a) (nerve b) :=
  Literal.move (table a) (table b) (classesMap (Prescribed.change a b g v e))

theorem action (p : TopPair N) (u : π₀ (piece a p)) :
    (map a b g v e).app (pack a ⟨p,u⟩) =
      pack b ⟨p.map g,mapπ₀ (Prescribed.pieceMap a b g v e p) u⟩ := by
  apply Function.LeftInverse.injective (table b (topGlobe (n+1)).obj).back
  refine ((table b _).restore _).trans ?_
  refine (congrArg (classesMap (Prescribed.change a b g v e)).app
    (Literal.send_read (topEq a).symm ⟨p,u⟩)).trans ?_
  exact (congrArg Subtype.val (Prescribed.classify_natural a b g v e p u)).trans
    (Literal.send_read (topEq b).symm ⟨p.map g,mapπ₀ (Prescribed.pieceMap a b g v e p) u⟩).symm

end
end WeakUnits.Geometry.Sites.Skeleton.Exact
