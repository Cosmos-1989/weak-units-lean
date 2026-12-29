module
public import WeakUnits.GluedRestriction

@[expose] public section

/-! # Keeping the glued family in the same supply of labels -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
namespace Linking
variable (g : Linking D u p q)

open Classical in
def bundle (v : Room V) (t : Tags X V) (w : Tags Y V) : Tags g.space V :=
  fun {n} s => v.store n (w s.outer) fun _ f =>
    if h : D.has (B.act f s.base) then t (s.inner f h) else v.blank

theorem sized (v : Room V) (a : Sized V p) (b : Sized V q) : Sized V g.projection := by
  obtain ⟨t,m⟩ := a
  obtain ⟨w,k⟩ := b
  refine ⟨g.bundle v t w,?_⟩
  intro n x y l e
  obtain ⟨f,r⟩ := v.separate e
  have z : x.base = y.base := l
  refine Piece.ext z (k _ _ (x.over.symm.trans (z.trans y.over)) f) ?_
  intro j i a b
  apply m
  · exact (x.meet i a).symm.trans ((congrArg u.app (Subtype.ext
      (congrArg (B.act i) z))).trans (y.meet i b))
  have h := congrFun (congrFun r j) i
  simpa only [dite_eq_left a,dite_eq_left b] using h

end Linking
end
end WeakUnits.Pasting.Horn.Classifier
