module
public import WeakUnits.NerveFamilies

@[expose] public section

/-! # Composing hom diagrams over each matching pair of parallel boundaries -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
variable (F : Family S (n+1)) {x y : (theta n).Obj} {u v w : F.vertices.Ends}

abbrev edge (a) (p q : F.vertices.X a) : F.vertices.Ends := ⟨a,p,q⟩
noncomputable abbrev Arrow (x : (theta n).Obj) (u : F.vertices.Ends) := (F.higher u).obj x

noncomputable def low (f : S.P i a b c) {p q : F.vertices.X a} {r t : F.vertices.X b}
    (l : F.Arrow x (F.edge a p q)) (m : F.Arrow x (F.edge b r t)) :
    F.Arrow x (F.edge c (F.act f p r) (F.act f q t)) :=
  (F.action f).onArrows l m

noncomputable def high {p q r : F.vertices.X a}
    (l : F.Arrow x (F.edge a p q)) (m : F.Arrow x (F.edge a q r)) :
    F.Arrow x (F.edge a p r) :=
  compose (F.spine_at a) l m

def Graph (_h : F.vertices.Join i u v w) (l : F.Arrow x u) (m : F.Arrow x v)
    (r : F.Arrow x w) : Prop :=
  (∀ f : S.P i u.wall v.wall w.wall, r.val = F.act (x := susp x) f l.val m.val) ∧
  (i.val = d → ∀ (h : u.wall = w.wall) (k : v.wall = w.wall),
    r.val = product (F.spine_at w.wall) (x := x)
      (h ▸ (show (homs (C := theta n) (F.nerve u.wall)).obj x from l.val))
      (k ▸ (show (homs (C := theta n) (F.nerve v.wall)).obj x from m.val)))

theorem total (h : F.vertices.Join i u v w) (l : F.Arrow x u) (m : F.Arrow x v) :
    ∃ r, F.Graph h l m r := by
  cases h with
  | low f => exact ⟨F.low f l m,fun _ => rfl,fun h => (Nat.ne_of_lt (S.below f) h).elim⟩
  | top k => exact ⟨F.high l m,fun f => (Nat.ne_of_lt (S.below f) k).elim,fun _ _ _ => rfl⟩

noncomputable def multiply {x} : Ops (F.Arrow x) F.vertices.next.P :=
  fun h l m => (F.total h l m).choose

theorem graph (h : F.vertices.Join i u v w) (l : F.Arrow x u) (m : F.Arrow x v) :
    F.Graph h l m (F.multiply h l m) := (F.total h l m).choose_spec

theorem low_eq (f : S.P i a b c) {p q : F.vertices.X a} {r t : F.vertices.X b}
    (l : F.Arrow x (F.edge a p q)) (m : F.Arrow x (F.edge b r t)) :
    F.multiply (.low f p q r t) l m = F.low f l m := by
  have h := F.graph (.low f p q r t) l m
  exact Subtype.ext (h.1 f)

theorem high_eq (k : i.val = d) {p q r : F.vertices.X a}
    (l : F.Arrow x (F.edge a p q)) (m : F.Arrow x (F.edge a q r)) :
    F.multiply (.top k p q r) l m = F.high l m := by
  have h := F.graph (.top k p q r) l m
  exact Subtype.ext (h.2 k rfl rfl)

end Family
end WeakUnits.Cells
