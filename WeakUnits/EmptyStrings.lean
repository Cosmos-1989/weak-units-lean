module
public import WeakUnits.WordFibre
public import WeakUnits.PartAsObject

@[expose] public section

/-! # A vanishing total and its behaviour along arbitrary shape maps -/
namespace WeakUnits.Interval
open Theta
variable {C : Type} {A B : Category C} {n m : Nat}

theorem Length.constant (L : Length A) {p : Chain A n} (h : L.rank p.total = 0) :
    p = Chain.point A (A.src p.total) n := by
  apply Chain.ext
  intro i j a b
  let k := p.join 0 i j (Nat.zero_le _) a b
  have l := L.add k
  have w := L.add (p.cut j b)
  have t := (L.zero _).mp (show L.rank (p.part 0 i (Nat.zero_le _) (Nat.le_trans a b)) = 0 by omega)
  have u := (L.zero _).mp (show L.rank (p.part i j a b) = 0 by omega)
  exact Eq.trans u (congrArg A.unit
    (k.1.symm.trans (t.equal.trans (p.cut _ _).src.symm)))

theorem Length.res_zero (L : Length A) {p : Chain A n} (h : L.rank p.total = 0)
    (f : Pasting.Arrow m n) : (p.res f).total = p.total := by rw [L.constant h]; rfl

namespace Stack.Label
variable {T : Stack A B} {X Y : Board}

theorem flat_path (p : Label T X) (L : Length A) (h : ∀ t, L.rank (p.string t).total = 0)
    {x} (f : Enriched.Pick x X) (i j a b) : (p.path f i j a b).total = p.base.part i j a b := by
  induction a with
  | refl => rw [path_point,Chain.vertices,base_vertex]; rfl
  | @step j a ih =>
    have r := p.path_fit f i j (j+1) a (Nat.le_succ j) b
    rw [path_mul p f i j (j+1) a (Nat.le_succ _) b,T.total r,ih (Nat.le_of_lt b),
      path_edge p f ⟨j,b⟩,L.res_zero (h _),← base_edge]
    exact (p.base.join _ _ _ _ _ _).2

theorem flat_base (p : Label T Y) (L : Length A) (h : ∀ t, L.rank (p.string t).total = 0)
    (f : Hom X Y) : (p.pull f).base = p.base.res f.outer := by
  apply Chain.eq_edge
  · intro i
    rw [base_edge,res_string,p.flat_path L h]
    rfl
  rw [Chain.total_src,Chain.total_src,base_vertex]
  exact (p.base_vertex _ (f.outer.bound 0 (Nat.zero_le _))).symm

theorem flat_ext {p q : Label T Y} (L : Length A) (h : ∀ t, L.rank (p.string t).total = 0)
    (k : ∀ t, L.rank (q.string t).total = 0) (e : p.base = q.base) : p = q := by
  apply Enriched.Panel.ext
  · intro i hi
    rw [← base_vertex,← base_vertex,e]
  intro i
  change p.string i = q.string i
  rw [L.constant (h i),L.constant (k i),← base_edge,← base_edge,e]

end Stack.Label
end WeakUnits.Interval

namespace WeakUnits.Rewriting.Incidence
open Interval Theta Site
variable {E : Type} (G : Incidence E)

noncomputable def point₁ : NatMap (discrete (theta 1) G.Obj) G.grade₁.lower.asPre where
  app x := ⟨Chain.point G.paths x _,rfl⟩
  natural _ _ := rfl

noncomputable def objects₁ : SetIso (discrete (theta 1) G.Obj) G.grade₁.lower.asPre :=
  G.point₁.iso (by
    intro x i j h
    exact congrArg (fun t : G.grade₁.lower.asPre.obj x =>
      (Chain.total (A := G.paths) (n := Shape.len x) t.val).src) h) (by
    intro x p
    let a : Chain G.paths (Shape.len x) := p.val
    exact ⟨a.total.src,Subtype.ext (G.length.constant (p := a) p.property).symm⟩)

end WeakUnits.Rewriting.Incidence
