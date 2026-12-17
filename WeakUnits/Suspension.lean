module
public import WeakUnits.GlobeHeight
public import WeakUnits.WreathNerve
public import WeakUnits.FixedLower

@[expose] public section

/-! # Vertices, columns and suspension in the wreath product -/
namespace WeakUnits.Theta.Strings
open Site Pasting Collapse.Wreath
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat}

abbrev pt (C : Cat) := horizontal C 0

def vertex (X : Shape C) (i : Nat) (hi : i ≤ X.len) : Hom (pt C) X :=
  ⟨⟨fun _ _ => i,fun _ _ => hi,fun _ _ _ _ _ => Nat.le_refl _⟩,fun j => Fin.elim0 j⟩

theorem point_one {p q : Hom (pt C) X} (h : p.outer.first = q.outer.first) : p = q := by
  refine Hom.ext (Arrow.ext ?_) (fun i => Fin.elim0 i)
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h

theorem point_repr (p : Hom (pt C) X) :
    p = vertex X p.outer.first (p.outer.bound _ _) := point_one rfl

theorem vertex_inert (S : Support C) (i hi) :
    (Support.wreathSystem S).inert (vertex X i hi) := by
  refine ⟨?_,fun j => Fin.elim0 j⟩
  intro j h
  obtain rfl := Nat.eq_zero_of_le_zero h
  rfl

theorem vertex_mul (f : Hom X Y) (i hi) :
    mul (vertex X i hi) f = vertex Y _ (f.outer.bound i hi) := point_one rfl

theorem vertex_pt : vertex (pt C) 0 (Nat.le_refl _) = unit (pt C) := point_one rfl

def source (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 0 (Nat.zero_le _)
def target (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 1 (Nat.le_refl _)

def up (f : C.hom x y) : Hom (susp x) (susp y) := ⟨Arrow.ident 1,fun _ _ _ => f⟩

theorem up_unit (x : C.Obj) : up (C.unit x) = unit (susp x) := by
  refine Hom.ext rfl ?_
  intro i j h _
  obtain rfl := cross_id h
  rfl

theorem up_mul (f : C.hom x y) (g : C.hom y z) :
    mul (up f) (up g) = up (C.mul f g) := by
  refine Hom.ext rfl ?_
  intro i j h k
  obtain rfl := cross_id k
  exact component (up f) (up g) i i i (self i) (self i) h

theorem up_edge (f : C.hom x y) (j : Fin X.len) (g : C.hom y (X.slot j)) :
    mul (up f) (edge j g) = edge j (C.mul f g) := by
  refine Hom.ext rfl ?_
  intro i k h l
  obtain rfl := edge_unique _ l
  exact component (up f) (edge j g) i i j (self i) l h

theorem edge_left (j : Fin X.len) (f : C.hom x (X.slot j)) :
    mul (source x) (edge j f) = vertex X j.val (Nat.le_of_lt j.isLt) := point_one rfl

theorem edge_right (j : Fin X.len) (f : C.hom x (X.slot j)) :
    mul (target x) (edge j f) = vertex X (j.val+1) j.isLt := point_one rfl

def column (X : Shape C) (j : Fin X.len) : Hom (susp (X.slot j)) X :=
  edge j (C.unit _)

theorem up_column (j : Fin X.len) (f : C.hom x (X.slot j)) :
    mul (up f) (column X j) = edge j f := by
  unfold column
  rw [up_edge,C.right]

theorem single (f : C.hom x y) :
    edge (X := susp y) (0 : Fin 1) f = up f := by
  refine Hom.ext (Arrow.ext fun _ _ => Nat.zero_add _) ?_
  intro i j h _
  obtain rfl := edge_unique (0 : Fin 1) h
  rfl

noncomputable def suspension (C : Cat) : Fun C (wreath C) :=
  ⟨susp,up,up_unit,fun f g => (up_mul f g).symm⟩

theorem pt_globe (S : Support C) : (Support.wreathSystem S).globe (pt C) :=
  ⟨Nat.zero_le _,fun i => Fin.elim0 i⟩

theorem globe_cases (X : Shape C) (h : (Support.wreathSystem S).globe X) :
    X = pt C ∨ ∃ x, S.globe x ∧ X = susp x := by
  rcases X with ⟨m,v⟩
  have l : m ≤ 1 := h.1
  rcases Nat.eq_or_lt_of_le l with rfl|k
  · exact .inr ⟨v 0,h.2 _,congrArg (Shape.mk 1) (funext fun i => congrArg v (Subsingleton.elim i 0))⟩
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k)
  exact .inl (congrArg (Shape.mk 0) (funext fun i => Fin.elim0 i))

end WeakUnits.Theta.Strings
