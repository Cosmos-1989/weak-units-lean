module
public import WeakUnits.DecodingStrings

@[expose] public section

/-! # Composition detected by the outside face of a two-column shape -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Family.Mark
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {A : Layer S} {L : Layer T} {h : d < w}
    {J : Cat} {W : Wide J} {X Y : Shape J} {x y : J.Obj} {a b c : B}
    {N : System A.next W} {M : System L.next W}
    (u : Map f (extend h N) (extend h M))
variable {i j k : A.X a} (s : (N.atShape x).X (bd i j)) (t : (N.atShape x).X (bd j k))

theorem push_bin : push u (String.bin (N := N) s t) =
    String.bin (N := M) (u := (outer u).val _ i) (v := (outer u).val _ j)
      (w := (outer u).val _ k) (cell u x _ s) (cell u x _ t) := by
  apply String.ext
  · intro m l
    rw [vertex]
    match m with
    | 0 => rfl
    | 1 => rfl
    | _+2 => rfl
  intro l
  refine (component u _ l).trans ?_
  refine Fin.cases ?_ (fun p => ?_) l
  · rfl
  refine Fin.cases ?_ (fun q => Fin.elim0 q) p
  rfl

theorem cell_top :
    cell u x _ ((N.atShape x).op (high h i j k) s t) =
      (M.atShape x).op ((outer u).next.joint (high h i j k)) (cell u x _ s) (cell u x _ t) := by
  apply bead_one (N := M)
  have e := natural u (String.bin (N := N) s t) _ (positive_leg W x .out)
  erw [String.outside _ _ h,push_bin u,bead u,String.outside _ _ h] at e
  exact e

end
end WeakUnits.Cells.Native.Decoding
