module
public import WeakUnits.FamilyComposition

@[expose] public section

/-! # All strict laws after descending one globular dimension -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
variable (F : Family S (n+1)) {x y : (theta n).Obj} {u v w : F.vertices.Ends}

theorem wall (h : F.vertices.Join i u v w) (t : i.val < d) : S.P i u.wall v.wall w.wall := by
  cases h with
  | low p => exact p
  | top k => exact (Nat.ne_of_lt t k).elim

theorem lower_value (h : F.vertices.Join i u v w) (t : i.val < d)
    (l : F.Arrow x u) (m : F.Arrow x v) :
    (F.multiply h l m).val = F.act (x := susp x) (F.wall h t) l.val m.val :=
  (F.graph _ _ _).1 _

theorem associative {a b c e g r : F.vertices.Ends}
    (p : F.vertices.Join i a b e) (q : F.vertices.Join i e c r)
    (h : F.vertices.Join i b c g) (k : F.vertices.Join i a g r)
    (l : F.Arrow x a) (m : F.Arrow x b) (t : F.Arrow x c) :
    F.multiply q (F.multiply p l m) t = F.multiply k l (F.multiply h m t) := by
  by_cases u : i.val < d
  · apply Subtype.ext
    rw [F.lower_value q u,F.lower_value k u,F.lower_value p u,F.lower_value h u]
    exact (F.laws (susp x)).1 _ _ _ _ l.val m.val t.val
  cases p with
  | low a => exact (u (S.below a)).elim
  | top z a b c =>
    cases h with
    | low a => exact (u (S.below a)).elim
    | top _ _ _ r =>
      cases F.vertices.unique q (.top z a c r)
      rw [F.high_eq z,F.high_eq z,F.high_eq z,F.high_eq z]
      exact compose_assoc _ l m t

theorem interchange {a b c r e f g h k : F.vertices.Ends} (ij : i < j)
    (ab : F.vertices.Join j a b e) (cd : F.vertices.Join j c r f)
    (ef : F.vertices.Join i e f k) (ac : F.vertices.Join i a c g)
    (bd : F.vertices.Join i b r h) (gh : F.vertices.Join j g h k)
    (l : F.Arrow x a) (m : F.Arrow x b) (p : F.Arrow x c) (q : F.Arrow x r) :
    F.multiply ef (F.multiply ab l m) (F.multiply cd p q) =
      F.multiply gh (F.multiply ac l p) (F.multiply bd m q) := by
  have t : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ (F.vertices.bound ab))
  by_cases u : j.val < d
  · apply Subtype.ext
    rw [F.lower_value ef t,F.lower_value gh u,F.lower_value ab u,F.lower_value cd u,
      F.lower_value ac t,F.lower_value bd t]
    exact (F.laws (susp x)).2 ij _ _ _ _ _ _ l.val m.val p.val q.val
  cases ab with
  | low a => exact (u (S.below a)).elim
  | top z a b c =>
    cases cd with
    | low a => exact (u (S.below a)).elim
    | top _ r s w =>
      cases ac with
      | top v => exact (Nat.ne_of_lt t v).elim
      | low f =>
        cases F.vertices.unique bd (.low f b c s w)
        cases F.vertices.unique ef (.low f a c r w)
        erw [F.high_eq z,F.high_eq z,F.low_eq,F.low_eq,F.low_eq,F.high_eq z]
        exact (F.action f).interchange _ _ _ l m p q

theorem restriction (f : (theta n).hom y x) (p : F.vertices.Join i u v w)
    (l : F.Arrow x u) (m : F.Arrow x v) :
    (F.higher w).res f (F.multiply p l m) =
      F.multiply p ((F.higher u).res f l) ((F.higher v).res f m) := by
  cases p with
  | low h =>
    rw [F.low_eq,F.low_eq]
    exact Subtype.ext (F.natural (up f) h l.val m.val)
  | top k =>
    rw [F.high_eq k,F.high_eq k]
    exact compose_res _ _ _ _

noncomputable def next : Family F.vertices.next n where
  nerve := F.higher
  strict := F.higher_strict
  act := F.multiply
  laws _ := ⟨F.associative,F.interchange⟩
  natural f := F.restriction f

end Family
end WeakUnits.Cells
