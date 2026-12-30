module
public import WeakUnits.DecodingBinary

@[expose] public section

/-! # The induced transformation on hom systems retains all lower products -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Family.Mark
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {A : Layer S} {L : Layer T} {h : d < w}
    {J : Cat} {W : Wide J} {X Y : Shape J} {x y : J.Obj} {a b c : B}
    {N : System A.next W} {M : System L.next W}
    (u : Map f (extend h N) (extend h M))
theorem product_heq {R Q Z D : L.Ends} {i} (p : L.next.P i R Q Z)
    (q : L.next.P i R Q D) (s : (M.atShape x).X R) (t : (M.atShape x).X Q) :
    HEq ((M.atShape x).op p s t) ((M.atShape x).op q s t) := by
  cases L.next.unique p q
  rfl

theorem cell_low {i} (p : S.P i a b c) {j k : A.X a} {r l : A.X b}
    (s : (N.atShape x).X (bd j k)) (t : (N.atShape x).X (bd r l)) :
    cell u x _ ((N.atShape x).op (low p j k r l) s t) =
      (M.atShape x).op ((outer u).next.joint (low p j k r l))
        (cell u x _ s) (cell u x _ t) := by
  have e := multiply u p (String.bead (N := N) s) (String.bead (N := N) t)
  erw [String.bead_mul,bead u,bead u,bead u,String.bead_mul] at e
  have t' := congrArg (String.readBead M x) e
  erw [String.decode,String.decode] at t'
  exact eq_of_heq ((Sigma.mk.inj t').2.trans
    (product_heq (M := M) _ _ (cell u x _ s) (cell u x _ t)))

def inner : Map (outer u).next N M where
  atShape x := {
    val := cell u x
    mult := by
      intro i a b c p s t
      cases p with
      | low q => exact cell_low u q s t
      | top hi =>
        obtain rfl : i = (⟨d,h⟩ : Fin w) := Fin.ext hi
        exact cell_top u s t }
  natural g z v := cell_natural u v g z

end
end WeakUnits.Cells.Native.Decoding
