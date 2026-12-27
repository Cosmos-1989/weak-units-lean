module
public import WeakUnits.NativeDisks

@[expose] public section

/-! # Positive pullback at a single hom and its two faces -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

namespace String
variable {l m u : Nat}

variable (h : d < directions) {b : A.Ends} (v : (N.atShape x).X b)

theorem source : (bead (N := N) v).along h (Strings.source x) (vertex_mem W _ _) =
    point N b.src :=
  ext (fun _ _ => rfl) fun j => Fin.elim0 j

theorem target : (bead (N := N) v).along h (Strings.target x) (vertex_mem W _ _) =
    point N b.tgt :=
  ext (fun _ _ => rfl) fun j => Fin.elim0 j

theorem up (g : J.hom y x) (t : W.has g) :
    (bead (N := N) v).along h (Strings.up g) (up_mem t) =
      bead (N := N) ((N.pull g t).val _ v) := by
  refine ext (fun k _ => by cases k <;> rfl) ?_
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact heq_of_eq ((bead (N := N) v).singleton h (l := 0) (Nat.le_refl _)
    (picked (Strings.up g) (up_mem t) (0 : Fin 1)))

theorem point_empty (r : String N a (pt J)) :
    point N (r.node 0 (Nat.le_refl _)) = r := by
  refine ext ?_ (fun j => Fin.elim0 j)
  intro j b
  obtain rfl := Nat.eq_zero_of_le_zero b
  rfl

end String
end Native
end
end WeakUnits.Cells
