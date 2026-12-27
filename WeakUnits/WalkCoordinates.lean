module
public import WeakUnits.WalkSpelling
public import WeakUnits.ChainBuilder

@[expose] public section

/-! # Changing coordinates between positive strings and composable free arrows -/
namespace WeakUnits.Cells.Plane.PathCode
open Native Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Native.FreeSource Native.Diagram Rewriting Rewriting.Incidence
noncomputable section
variable {O : Type} {E : (objects O).Ends → Type} {X Y : Shape (theta 0)}
open Interval
abbrev strand (E : (objects O).Ends → Type) (X : Shape (theta 0)) :=
  Native.String (A := objects O) (constant (paths E) (site 0)) PUnit.unit X
abbrev Strings (E : (objects O).Ends → Type) (X : Shape (theta 0)) :=
  Length.Strings (graphOf E).paths X.len

def spokes (s : strand E X) : Chain.Spokes (graphOf E).paths X.len where
  obj := s.node
  arr i := encode ⟨_,s.cell i⟩
  src _ := rfl
  dst _ := rfl

def expand (s : strand E X) : Strings E X :=
  ⟨(spokes s).build,fun i => (spokes s).build_edge i ▸ nonempty _⟩

theorem expand_node (s : strand E X) (i h) :
    (expand s).val.vertex i h = s.node i h := (spokes s).build_vertex i h

theorem expand_edge (s : strand E X) (i) :
    (expand s).val.edge i = encode ⟨_,s.cell i⟩ := (spokes s).build_edge i

theorem strings_ext {r s : Strings E X}
    (v : ∀ i h, r.val.vertex i h = s.val.vertex i h)
    (q : ∀ i, r.val.edge i = s.val.edge i) : r = s :=
  Subtype.ext (Chain.ext fun i _ _ _ => Chain.part_eq (v i _) (fun j _ _ => q j))

theorem expand_inj : Function.Injective (expand (E := E) (X := X)) := by
  intro s t p
  refine Native.String.ext (fun i h => (expand_node s i h).symm.trans
    ((congrArg (fun r : Strings E X => r.val.vertex i h) p).trans (expand_node t i h))) ?_
  intro j
  exact (Piece.mk.inj (faithful ((expand_edge s j).symm.trans
    ((congrArg (fun r : Strings E X => r.val.edge j) p).trans (expand_edge t j))))).2

theorem expand_surj (r : Strings E X) : ∃ s : strand E X, expand s = r := by
  have k (i : Fin X.len) := realizes (E := E) (p := r.val.edge i)
    (r.property i) (r.val.edge_src i) (r.val.edge_dst i)
  let s : strand E X := ⟨r.val.vertex,fun i => (k i).choose⟩
  exact ⟨s,strings_ext (X := X) (expand_node s) (fun i =>
    (expand_edge s i).trans (k i).choose_spec)⟩

theorem encode_mul {a b c : Piece (paths E)} (p : H a b c) :
    (graphOf E).paths.Seq (encode a) (encode b) (encode c) := by
  have h : (encode a).dst = (encode b).src :=
    congrArg (fun z : Piece (objects O) => z.val) p.line.2.1
  exact ⟨h,((graphOf E).multiply_eq h).trans (Arrow.ext
    (congrArg (fun z : Piece (objects O) => z.val) p.line.1.symm)
    (congrArg (fun z : Piece (objects O) => z.val) p.line.2.2.symm) (cat p).symm)⟩

theorem expand_read (s : strand E X) {l u : Nat} (h : l < u) (k : u ≤ X.len)
    {x} (e : Native.String.Pick (site 0) X x l u) :
    (expand s).val.part l u (Nat.le_of_lt h) k =
      encode ⟨_,s.read (by decide) _ _ h k e⟩ := by
  induction h with
  | refl =>
    rw [Native.String.singleton]
    exact expand_edge s ⟨l,k⟩
  | @step j t ih =>
    rw [Native.String.snoc _ _ t]
    have u := (expand s).val.join l j (j+1) (Nat.le_of_lt t) (Nat.le_succ _) k
    have b := ih (Nat.le_of_lt k) (e.clip (Nat.le_refl _) (Nat.le_succ _))
    have c := expand_edge s ⟨j,k⟩
    unfold Chain.edge at c
    rw [b,c] at u
    exact u.det (encode_mul (.join (high (by decide) _ _ _) _ _))

end
end WeakUnits.Cells.Plane.PathCode
