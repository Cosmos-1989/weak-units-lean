module
public import WeakUnits.SpineDecomposition

@[expose] public section

/-! # Compatible values on overlapping edges with constant endpoints -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace FixedSpine
open CSS (row rowMap spine)
open Rows (act)
variable {X Y : Space.{1} 1} {T : Space.{1} 0} {a : Tuple X m} {d : Delta n m}

abbrev edges (a : Tuple X m) := product (edgeFibre a)

structure Value (z : (edges a).pt () k) (d : Delta n m) (x : X.pt (key n) k) : Prop where
  point : Const d → x = Transfer.vertex a d () k
  edge : ∀ (i : Fin m) (t : Delta n 1), t.comp (spineEdge i) = d →
    x = eval X t (z i).val

theorem has_value (z : (edges a).pt () k) (h : Short d) : ∃ x, Value z d x := by
  by_cases c : Const d
  · refine ⟨Transfer.vertex a d () k,fun _ => rfl,?_⟩
    rintro i t rfl
    exact (eval_const (edge_const c) (z i)).symm
  obtain ⟨i,t,e⟩ := factor h c
  refine ⟨eval X t (z i).val,fun u => (c u).elim,?_⟩
  intro j b r
  obtain ⟨rfl,rfl⟩ := unique_edge c e r
  rfl

def value (z : (edges a).pt () k) (d : Delta n m) (h : Short d) : X.pt (key n) k :=
  (has_value z h).choose

theorem spec (z : (edges a).pt () k) (h : Short d) : Value z d (value z d h) :=
  (has_value z h).choose_spec

theorem value_natural (z : (edges a).pt () l) (h : Short d) {r : Nat}
    (b : Delta r n) (s : Delta k l) :
    value ((edges a).res () s z) (b.comp d) (h.pre b) = X.res (op b) s (value z d h) := by
  by_cases c : Const d
  · rw [(spec _ _).point (c.pre b),(spec z h).point c]
    exact (Transfer.vertex_res (n := 0) (a := a) (p := ()) (q := ()) c b () s).symm
  obtain ⟨i,t,rfl⟩ := factor h c
  rw [(spec _ (h.pre b)).edge i (b.comp t) rfl,(spec z h).edge i t rfl]
  exact (Transfer.transpose (Hom.id (edgeFibre a i))).nat (op b) s (t,z i)

theorem value_segal (x : (fibre X a).pt () k) (h : Short d) :
    value ((segalMap a).app x) d h = eval X d x.val := by
  by_cases c : Const d
  · exact ((spec _ h).point c).trans (eval_const c x).symm
  obtain ⟨i,t,rfl⟩ := factor h c
  exact ((spec _ h).edge i t rfl).trans (Rows.act_comp X t (spineEdge i) x.val)

end FixedSpine
end
end WeakUnits.Rezk.Kan.MG
