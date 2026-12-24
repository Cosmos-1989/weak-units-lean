module
public import WeakUnits.PanelFragments

@[expose] public section

/-! # Every positive globe restriction is an algebraic subword of the panel product -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Interval
variable {Q : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

namespace Fragment
variable {s : Label G X}

theorem singleton (s : Label G X) (w : l+1 ≤ X.outer.len) (e : Requests X l (l+1)) :
    cellOf (part s (Nat.lt_succ_self l) w e) =
      request (P := X.slot ⟨l,w⟩) (row s ⟨l,w⟩) _
        (e ⟨l,w⟩ (Nat.le_refl _) (Nat.lt_succ_self l)).property :=
  congrArg (cellOf (G := G)) (congrArg (Piece.mk _ (A := headLayer (Band.vertical G)))
    (s.val.singleton (by decide) w e))

theorem combine (s : Label G X) (p : l < m) (q : m < u) (v : u ≤ X.outer.len)
    (e : Requests X l u) :
    H (cellOf (part s p (Nat.le_trans (Nat.le_of_lt q) v)
          (e.clip (Nat.le_refl _) (Nat.le_of_lt q))))
      (cellOf (part s q v (e.clip (Nat.le_of_lt p) (Nat.le_refl _))))
      (cellOf (part s (Nat.lt_trans p q) v e)) := by
  have t : H (part s p (Nat.le_trans (Nat.le_of_lt q) v) (e.clip (Nat.le_refl _) (Nat.le_of_lt q)))
      (part s q v (e.clip (Nat.le_of_lt p) (Nat.le_refl _))) (part s (Nat.lt_trans p q) v e) := by
    unfold part
    have h := s.val.split (by decide) p q v e
    rw [← h]
    exact .join (high (by decide) _ _ _) _ _
  exact Band.multiply t (0 : Fin 1)

theorem each (s : Label G X) (p : l < u) (w : u ≤ X.outer.len) (e : Requests X l u) :
    Subword (cellOf (part s p w e)) (slice s p w) := by
  induction p with
  | refl =>
    rw [singleton,Panel.one s ⟨l,w⟩]
    exact requested _ _ _
  | @step u p ih =>
    refine .pair (combine s p (Nat.lt_succ_self _) w e)
      (interval s p (Nat.lt_succ_self _) w) (ih _ _) ?_
    rw [singleton,Panel.one s ⟨u,w⟩]
    exact requested _ _ _

theorem globe (s : Label G X) (f : (theta 2).hom (topGlobe 2).obj X.shape) (e : (site 2).has f) :
    Subword (readDisk (((FreeSource.two G).pull f e).val _ s.val)) (product s) := by
  let F : Theta.Hom (susp (topGlobe 1).obj) X.outer := f
  have v : (site 1).step.has F := e
  exact (each s (v.1.step (0 : Fin 1)) (F.outer.bound 1 (Nat.le_refl _))
    (picked F v (0 : Fin 1))).trans (horizontal s _ _)

end Fragment

end Panel

end
end WeakUnits.Cells.Plane
