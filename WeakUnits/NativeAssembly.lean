module
public import WeakUnits.NativeImage
public import WeakUnits.SelectedSuspension

@[expose] public section

/-! # Bijection between iterated strings and selected ambient grids -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

namespace Image
variable {F : Family S (n+1)} {A : Layer S}
    {N : System A.next (site n)} {M : Mark F A} {G : Grids M.inside} (u : Image N G)
    {x y : (theta n).Obj} {X Y : Shape (theta n)} {l m k : Nat}

def encode (r : String N a X) : M.Grid G a X :=
  ⟨r.node,fun j => ⟨u.out (r.cell j),u.good _⟩⟩

def decode (r : M.Grid G a X) : String N a X :=
  ⟨r.obj,fun j => (u.onto _ (r.col j).property).choose⟩

theorem decode_encode (r : String N a X) : u.decode (u.encode r) = r :=
  String.ext (fun _ _ => rfl) (fun j => heq_of_eq (u.inj (u.onto _ (u.good (r.cell j))).choose_spec))

theorem encode_decode (r : M.Grid G a X) : u.encode (u.decode r) = r := by
  apply Mark.Grid.faithful
  refine Strip.ext (fun _ _ => rfl) ?_
  exact fun j => congrArg Subtype.val (u.onto _ (r.col j).property).choose_spec

def join (r : String N a X) := (u.encode r).label M G

theorem vertex (r : String N a X) (i hi) :
    (F.nerve a).res (Strings.vertex X i hi) (u.join r) = M.val (r.node i hi) :=
  (F.spine_at a).obj ((u.encode r).strip M G) i hi

theorem column (r : String N a X) (j : Fin X.len) :
    (F.nerve a).res (Strings.column X j) (u.join r) = (u.out (r.cell j)).val :=
  (F.spine_at a).col ((u.encode r).strip M G) j

theorem point (v : A.X a) : u.join (String.point N v) = M.val v := by
  have e := u.vertex (String.point N v) 0 (Nat.le_refl _)
  exact ((F.nerve a).ident _).symm.trans
    ((congrArg (fun f => (F.nerve a).res f _) (vertex_pt (C := theta n)).symm).trans e)

theorem bead {b : A.Ends} (v : (N.atShape x).X b) :
    u.join (String.bead (N := N) v) = (u.out v).val :=
  (Mark.column_single (F := F) (a := b.wall) (x := x) _).symm.trans
    (u.column (String.bead (N := N) v) (0 : Fin 1))

theorem join_mul (p : S.P i a b c) (r : String N a X) (s : String N b X) :
    u.join (String.mul p r s) = F.act p (u.join r) (u.join s) := by
  apply (F.spine_at c).one
  apply Strip.ext
  · intro j hj
    refine (u.vertex _ j hj).trans ((M.mul _ _ _).trans ?_)
    exact ((both (F.act p) (u.vertex r j hj) (u.vertex s j hj)).symm.trans
      (F.natural _ p _ _).symm)
  intro j
  refine (u.column _ j).trans ?_
  have e := congrArg Subtype.val (u.mul (low p _ _ _ _) (r.cell j) (s.cell j))
  exact e.trans (((F.graph _ _ _).1 p).trans
    ((both (F.act p) (u.column r j) (u.column s j)).symm.trans (F.natural _ p _ _).symm))

end Image
end Native
end
end WeakUnits.Cells
