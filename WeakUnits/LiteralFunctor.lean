module
public import WeakUnits.LiteralMaps

@[expose] public section

/-! # Functoriality and the action on components at the highest globe -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
open Collapse
variable {n : Nat} {N M L : SetPre (theta n)} {T U V : Pre (theta (n+1))}
   (a : Transform N.const (T.pull (Reduction.top n).i))
   (b : Transform M.const (U.pull (Reduction.top n).i))
   (c : Transform L.const (V.pull (Reduction.top n).i))


variable (g : NatMap N M) (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b)

theorem map_top (p : TopPair N) (d : (TopPair.stratum a p).components) :
    (map a b g v e).app (pack a ⟨p,d⟩) =
      pack b ⟨p.map g,(TopPair.onStratum a b g v e p).components d⟩ := by
  apply Function.LeftInverse.injective (table b (topGlobe (n+1)).obj).back
  refine ((table b _).restore _).trans ?_
  refine (congrArg (assignedChange g v e).pi.app (send_read (above a).symm ⟨p,d⟩)).trans ?_
  exact (assemble_map a b g v e p d).trans (send_read (above b).symm _).symm

theorem map_one : map a a (SetIso.refl N).to (Transform.id T) rfl =
    (SetIso.refl (nerve a)).to := by
  apply NatMap.ext
  intro x t
  have h : ∀ u : (assigned a).pi.obj x,
      (assignedChange (SetIso.refl N).to (Transform.id T) (a := a) (b := a) rfl).pi.app u = u :=
    fun u => Quotient.inductionOn u fun _ => rfl
  exact (congrArg (table a x).write (h _)).trans ((table a x).back _)

theorem map_seq (i : NatMap M L) (w : Transform U V)
    (d : b.thenMap (w.pull (Reduction.top n).i) = i.const.thenMap c)
    (k : a.thenMap ((v.thenMap w).pull (Reduction.top n).i) = (g.seq i).const.thenMap c) :
    (map a b g v e).seq (map b c i w d) = map a c (g.seq i) (v.thenMap w) k := by
  refine (move_comp (table a) (table b) (table c) (assignedChange g v e).pi
    (assignedChange i w d).pi).trans ?_
  apply NatMap.ext
  intro x t
  apply congrArg (table c x).write
  have h : ∀ u : (assigned a).pi.obj x,
      (assignedChange i w d).pi.app ((assignedChange g v e).pi.app u) =
        (assignedChange (g.seq i) (v.thenMap w) k).pi.app u :=
    fun u => Quotient.inductionOn u fun _ => rfl
  exact h _

end
end WeakUnits.Theta.Literal
