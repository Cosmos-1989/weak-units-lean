module
public import WeakUnits.FixedAlongPath
public import WeakUnits.RecognizedMaps
public import WeakUnits.InducedUniqueness

@[expose] public section

/-! # Transport of the relative unit test through a homotopy commuting square -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Pasting.Arc (atEnd Across)
variable {M : System S (site n)} {X : Pre (theta n)} {m : Nat}
    (D : Disks.Pair n)

variable {C : Type} {R : Signature C d w} {f : FaceMap S R} {N : System R (site n)}
    {Y : Pre (theta n)} {p : Mor (M.space a) (restrict (site n) X)}
    {q : Mor (N.space (f.map a)) (restrict (site n) Y)}
    {t : (M.atShape D.high).X a}

theorem Fixed.post (g : Transform X Y) (s : Fixed D p t) :
    Fixed D (p.seq (arrow (site n) g)) t := by
  obtain ⟨v,r,u,l,b,z⟩ := s
  refine ⟨v,r,(g.val _).app u,?_,?_,?_⟩
  · exact (Pasting.Arc.natural _ _ _).symm.trans (congrArg (g.val _).app l)
  · exact (Pasting.Arc.natural _ _ _).symm.trans ((congrArg (g.val _).app b).trans
      (g.natural _ _))
  intro j
  exact (g.natural (D.faces.face j) u).symm.trans ((congrArg (g.val _).app (z j)).trans
    ((g.val _).natural (Pasting.Arrow.drop 1) _))

theorem Fixed.pre (m : Map f M N) (s : Fixed D ((m.mor a).seq q) t) :
    Fixed D q ((m.atShape _).val a t) := by
  obtain ⟨v,r,u⟩ := s
  exact ⟨(m.atShape _).val a v,fun j => (m.natural _ (inert_mem n _ (D.faces.embedded j)) t).symm.trans
    (congrArg ((m.atShape D.low).val a) (r j)),u⟩

theorem Fixed.square (k : CompleteSegal Y) (m : Map f M N) (g : Transform X Y)
    (e : ((M.space a).maps (restrict (site n) Y)).cls (p.seq (arrow (site n) g)).plain =
         ((M.space a).maps (restrict (site n) Y)).cls ((m.mor a).seq q).plain)
    (s : Fixed D p t) : Fixed D q ((m.atShape _).val a t) :=
  Fixed.pre D m ((Fixed.transfer D ((Forms.thetaForms n).restrict_fibrant k.fibrant.injective)
    t e).mp (Fixed.post D g s))

end
end WeakUnits.Cells.Native.Recognition
