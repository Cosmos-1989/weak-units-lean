module
public import WeakUnits.ShiftedStrings

@[expose] public section

/-! # Compatibility of the change of directions with horizontal and lower products -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
    {f : Shift S T} {J : Theta.Cat} {W : Wide J} {a b c : B} {x y : J.Obj}
namespace Compare
variable {L : Layer T} {N : System (f.layer L).next W} {M : System L.next W}
    (q : Compare (f.next L) N M) {X Y : Shape J} {h : d < w} {j : e < v}
theorem same_product {D : Layer T} {A B' C' : C} {i k : Fin v} (z : i = k) (p : T.P i A B' C')
    (r : T.P k A B' C') (s : D.X A) (t : D.X B') : D.op p s t = D.op r s t := by
  cases z
  rfl

theorem top (h : d < w) (j : e < v) {r s t : (f.layer L).X a}
    (p : (N.atShape x).X (bd r s)) (z : (N.atShape x).X (bd s t)) :
    q.to _ _ ((N.atShape x).op (high h r s t) p z) =
      (M.atShape x).op (high (A := L) (a := f.wall a) j r s t) (q.to _ _ p) (q.to _ _ z) := by
  refine (q.mult (high h r s t) p z).trans ?_
  exact same_product (D := M.atShape x) (Fin.ext (f.current (i := ⟨d,h⟩) rfl)) _ _ _ _

theorem lower {i : Fin w} (p : S.P i a b c) (r : String N a X) (s : String N b X) :
    q.push (String.mul p r s) = String.mul (f.joint p) (q.push r) (q.push s) := by
  refine String.ext (fun _ _ => rfl) ?_
  intro k
  apply heq_of_eq
  refine (q.at_column (String.mul p r s) k).trans ?_
  refine (q.mult (low p _ _ _ _) (r.cell k) (s.cell k)).trans ?_
  exact String.pairEq ((M.atShape _).op (low (f.joint p) _ _ _ _))
    (q.at_column r k).symm (q.at_column s k).symm

theorem entry (r : String N a X) (k : Fin X.len)
    (t : {g : J.hom x (X.slot k) // W.has g}) :
    q.to x _ (r.entry k t) = (q.push r).entry k t :=
  (q.natural t.val t.property (r.cell k)).trans
    (congrArg ((M.pull t.val t.property).val _) (q.at_column r k).symm)

end Compare
end
end WeakUnits.Cells.Native.Shift
