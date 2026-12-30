module
public import WeakUnits.NativeBeadReading
public import WeakUnits.NativeBinary

@[expose] public section

/-! # Recovering the object map and every vertex from a positive transformation -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Family.Mark
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {A : Layer S} {L : Layer T} {h : d < w}
    {J : Cat} {W : Wide J} {X Y : Shape J} {x y : J.Obj} {a b c : B}
    {N : System A.next W} {M : System L.next W}
    (u : Map f (extend h N) (extend h M))
def push (r : String N a X) : String M (f.map a) X :=
  (u.atShape X).val a r

theorem natural (r : String N a Y) (k : Theta.Hom X Y) (v : W.step.has k) :
    push u (r.along h k v) = (push u r).along h k v :=
  u.natural k v r

theorem multiply {i} (p : S.P i a b c) (r : String N a X) (s : String N b X) :
    push u (String.mul p r s) = String.mul (f.joint p) (push u r) (push u s) :=
  (u.atShape X).mult p r s

def outer : Step f A L where
  val a t := (push u (String.point N t)).node 0 (Nat.le_refl _)
  mult := by
    intro i a b c p r s
    have e : String.point N (A.op p r s) =
        String.mul p (String.point N r) (String.point N s) :=
      String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)
    have d := (congrArg (push u) e).trans
      (multiply u p (String.point N r) (String.point N s))
    exact congrArg (fun t => t.node 0 (Nat.le_refl _)) d

theorem point (z : A.X a) : push u (String.point N z) = String.point M ((outer u).val a z) :=
  (String.point_empty _).symm

theorem vertex (r : String N a X) (k : Nat) (v : k ≤ X.len) :
    (push u r).node k v = (outer u).val a (r.node k v) := by
  have z : r.along h (Strings.vertex X k v) (vertex_mem W k v) = String.point N (r.node k v) :=
    String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)
  have e := ((natural u r _ (vertex_mem W k v)).symm.trans
    (congrArg (push u) z)).trans (point u _)
  exact congrArg (fun s => s.node 0 (Nat.le_refl _)) e

end
end WeakUnits.Cells.Native.Decoding
