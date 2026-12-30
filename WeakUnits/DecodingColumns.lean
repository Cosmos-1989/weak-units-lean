module
public import WeakUnits.DecodingVertices

@[expose] public section

/-! # Recovering the component of a positive transformation on every suspension -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Family.Mark
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {A : Layer S} {L : Layer T} {h : d < w}
    {J : Cat} {W : Wide J} {X Y : Shape J} {x y : J.Obj} {a b c : B}
    {N : System A.next W} {M : System L.next W}
    (u : Map f (extend h N) (extend h M))
theorem bead_one {Q : A.Ends} {v z : (N.atShape x).X Q}
    (e : String.bead (N := N) v = String.bead (N := N) z) : v = z :=
  eq_of_heq (Sigma.mk.inj (congrArg (String.readBead N x) e :
    (⟨Q,v⟩ : Σ b, (N.atShape x).X b) = ⟨Q,z⟩)).2

theorem exists_bead {Q : A.Ends} (v : (N.atShape x).X Q) :
    ∃ y : (M.atShape x).X ((outer u).next.map Q),
      String.bead (N := M) y = push u (String.bead (N := N) v) := by
  obtain ⟨i,j,t,e⟩ := String.as_bead (push u (String.bead (N := N) v))
  have l : i = (outer u).val Q.wall Q.src :=
    (congrArg (fun s => s.node 0 (Nat.zero_le _)) e).trans (vertex u _ _ _)
  have r : j = (outer u).val Q.wall Q.tgt :=
    (congrArg (fun s => s.node 1 (Nat.le_refl _)) e).trans (vertex u _ _ _)
  subst i j
  exact ⟨t,e⟩

def cell (x : J.Obj) (Q : A.Ends) (v : (N.atShape x).X Q) :
    (M.atShape x).X ((outer u).next.map Q) := (exists_bead u v).choose

theorem bead {Q : A.Ends} (v : (N.atShape x).X Q) :
    push u (String.bead (N := N) v) = String.bead (N := M) (cell u x Q v) :=
  (exists_bead u v).choose_spec.symm

theorem cell_natural {Q : A.Ends} (v : (N.atShape x).X Q) (k : J.hom y x) (z : W.has k) :
    cell u y _ ((N.pull k z).val Q v) =
      (M.pull k z).val ((outer u).next.map Q) (cell u x Q v) := by
  apply bead_one (N := M)
  erw [← bead u, ← String.up h v k z,natural u _ (Strings.up k) (up_mem z),
    bead u, String.up h (cell u x Q v) k z]
  rfl

end
end WeakUnits.Cells.Native.Decoding
