module
public import WeakUnits.AtomicStrings

@[expose] public section

/-! # The unique maximal horizontal subdivision -/
namespace WeakUnits.Interval
open Theta Join
variable {C : Type} {A : Category C} {a : C}

def Length.Nested (L : Length A) := ∀ {a b c d e}, A.Seq a b e → A.Seq c d e →
  L.rank a ≤ L.rank c → ∃ m, A.Seq a m c ∧ A.Seq m d b

namespace Column
variable {L : Length A} (r : L.Rigid) (t : L.Nested)

include r t in
theorem maximal {p : Column A a} (h : ∀ i, A.Atom (p.path.edge i))
    (q : Column A a) : q.Refines p := by
  apply of_marks L r
  rintro _ ⟨j,hj,rfl⟩
  apply Classical.byContradiction
  intro u
  obtain ⟨i,v,w⟩ := p.between L _ (q.ceiling L _ _) u
  have e := p.path.cut i.val (Nat.le_of_lt i.isLt)
  have f := p.path.cut (i.val+1) i.isLt
  have g := q.path.cut j hj
  rw [p.total] at e f
  rw [q.total] at g
  obtain ⟨x,b,_⟩ := t e g (Nat.le_of_lt v)
  obtain ⟨y,c,_⟩ := t g f (Nat.le_of_lt w)
  have axy : A.dst x = A.src y := b.dst.symm.trans c.1
  have both : A.Seq _ (A.mul x y) _ :=
    ⟨b.1.trans (A.source axy).symm,
      (A.assoc b.1 axy).symm.trans ((congrArg (fun x => A.mul x y) b.2).trans c.2)⟩
  have z : A.mul x y = p.path.edge i := (r both
    (p.path.join 0 i.val (i.val+1) (Nat.zero_le _) (Nat.le_succ _) i.isLt) rfl).2
  rcases h i x y ⟨axy,z⟩ with k|k
  · exact Nat.ne_of_lt v (congrArg L.rank (b.right k))
  exact Nat.ne_of_lt w (congrArg L.rank (c.right k))

include r t in
theorem terminal (a : C) : ∃ p : Column A a, (∀ i, A.Atom (p.path.edge i)) ∧
    ∀ q : Column A a, q.Refines p := by
  obtain ⟨p,h⟩ := atomic L a
  exact ⟨p,h,maximal r t h⟩

theorem only (p : Column A a) (e : p.n = 1) (i) : p.path.edge i = a := by
  rcases p with ⟨n,p,u,v⟩
  change n = 1 at e
  subst n
  change Fin 1 at i
  obtain rfl : i = 0 := Fin.ext (by omega)
  exact u

theorem positive (p : Column A a) (h : ¬ A.Idle a) : 0 < p.n :=
  (initial h p).le

end Column
end WeakUnits.Interval

namespace WeakUnits.Rewriting
open Interval
variable {P : Rules}

theorem planeNested (P : Rules) : (planeWidth P).Nested := by
  intro a b c d e h g w
  obtain ⟨x,r,s⟩ := Cell.nested (a := a) (b := b) (c := c) (f := d) (h.2.trans g.2.symm) w
  exact ⟨x,⟨rfl,r.symm⟩,⟨rfl,s.symm⟩⟩

theorem box_atom (P : Rules) (i : P.Box) : (free P).row.Atom (Cell.box P i) := by
  intro a b e
  exact (Cell.box_indecomposable (a := a) (b := b) e.2).imp Cell.blank Cell.blank

theorem plane_widest (a : Cell P) :
    ∃ p : Column (free P).row a, (∀ i, (free P).row.Atom (p.path.edge i)) ∧
      ∀ q : Column (free P).row a, q.Refines p :=
  Column.terminal (planeGrid P).rigid (planeNested P) a

theorem plane_base_finite (a : Cell P) : Join.FiniteOrder (Column.bases (free P).row a) :=
  Column.finite _ (planeGrid P).rigid a

end WeakUnits.Rewriting
