module
public import WeakUnits.Presentation

@[expose] public section

/-!
# Detection of collapses on globes

In a representable on Θₙ, a label is nondegenerate exactly when its
restrictions to all inert globes are nondegenerate. For arbitrary presheaves
the restrictions still suffice to detect nondegeneracy. In particular
a map out of a representable preserving nondegenerate globe labels
preserves the entire Eilenberg–Zilber decomposition.
-/
namespace WeakUnits.Theta.Collapse
open Site
variable {C : Cat} {S : Support C} (H : Collapse C S) {x y z : C.Obj} {X : SetPre C}

/-- For every nontrivial stabilizer there is a nontrivial stabilizer on
some inert globe. Conversely stabilizers on inert subshapes extend. -/
structure Cells (S : Support C) : Prop where
  point : ∀ x, ∃ (y : C.Obj) (i : C.hom y x), S.globe y ∧ S.inert i
  extend : ∀ {x y} (i : C.hom x y), S.inert i → ∀ (r : C.hom x x), r ≠ C.unit x →
    ∃ t : C.hom y y, t ≠ C.unit y ∧ ∀ {z} (f : C.hom y z),
      C.mul r (C.mul i f) = C.mul i f → C.mul t f = f
  detect : ∀ {x} (t : C.hom x x), t ≠ C.unit x →
    ∃ (g : C.Obj) (i : C.hom g x) (r : C.hom g g), S.globe g ∧ S.inert i ∧ r ≠ C.unit g ∧
      ∀ {z} (f : C.hom x z), C.mul t f = f → C.mul r (C.mul i f) = C.mul i f

variable (K : Cells S)
include H K

theorem restrict_inert {f : C.hom y z} (h : Nondegenerate S (yo z) f)
    {i : C.hom x y} (u : S.inert i) : Nondegenerate S (yo z) (C.mul i f) := by
  intro w p hp b e
  obtain ⟨s,hs⟩ := hp
  have eq : C.mul p s = C.unit x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,ht,m⟩ := K.extend i u _ ne
    apply ht
    apply H.stabilizer h
    apply m
    change C.hom w z at b
    change C.mul p b = C.mul i f at e
    rw [← e,C.assoc,← C.assoc s,hs,C.left]
  exact H.lower (f := s) ⟨p,eq⟩

theorem of_globes {a : X.obj x}
    (h : ∀ {g} (i : C.hom g x), S.globe g → S.inert i → Nondegenerate S X (X.res i a)) :
    Nondegenerate S X a := by
  intro y p hp b e
  obtain ⟨s,hs⟩ := hp
  have eq : C.mul p s = C.unit x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨g,i,r,hg,hi,hr,m⟩ := K.detect _ ne
    apply hr
    apply H.stabilizer (h i hg hi)
    have u := m p (by rw [C.assoc,hs,C.right])
    rw [← e,X.comp i,X.comp,u]
  exact H.lower (f := s) ⟨p,eq⟩

theorem on_globes (f : C.hom x z) :
    Nondegenerate S (yo z) f ↔ ∀ {g} (i : C.hom g x), S.globe g → S.inert i →
      Nondegenerate S (yo z) (C.mul i f) :=
  ⟨fun h _ _ _ u => restrict_inert H K h u, of_globes H K⟩

theorem preserves_iff {a : X.obj z} :
    Preserves (X := X) S a ↔ ∀ {g} (f : C.hom g z), S.globe g →
      Nondegenerate S (yo z) f → Nondegenerate S X (X.res f a) := by
  refine ⟨fun h _ f _ => h f,?_⟩
  intro h _ f hf
  apply of_globes H K
  intro g i hg hi
  rw [X.comp]
  exact h _ hg (restrict_inert H K hf hi)

end WeakUnits.Theta.Collapse

namespace WeakUnits.Theta.Collapse.Wreath
open WeakUnits.Pasting Support.Wreath
variable {C : Cat} {S : Support C} (H : Collapse C S) (K : Cells S)
  {X Y Z : Shape C} {n m : Nat}

def Joint (f : Arrow n m) (i : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) = f.atV (i.val+1) i.isLt

theorem at_eq (f : Arrow n m) {a b ha hb} (h : a = b) :
    f.atV a ha = f.atV b hb := by subst b; rfl

theorem fixed_joint {t : Hom X X} {i} (u : Joint t.outer i)
    {f : Hom X Y} (h : mul t f = f) : Joint f.outer i := by
  rw [← congrArg Hom.outer h]
  exact at_eq f.outer u

theorem joint_slot {e : Arrow n m} (h : Support.Ordinal.Inert e)
    {k : Nat} {f : Arrow m k} {i j} (a : Cross e i j) :
    Joint (e.comp f) i ↔ Joint f j := by
  have v := Support.Ordinal.pos h a
  have p := at_eq f (ha := e.bound _ (Nat.le_of_lt i.isLt)) (hb := Nat.le_of_lt j.isLt)
    ((h i.val _).trans v.symm)
  have q := at_eq f (ha := e.bound _ i.isLt) (hb := j.isLt)
    ((h (i.val+1) _).trans (congrArg Nat.succ v.symm))
  exact ⟨fun r => p.symm.trans (r.trans q),fun r => p.trans (r.trans q.symm)⟩

include H in
theorem erase_fixed (i : Fin X.len) :
    ∃ t : Hom X X, t ≠ unit X ∧ ∀ {Z : Shape C} (f : Hom X Z), Joint f.outer i → mul t f = f := by
  have u := split_shorten H X i
  obtain ⟨s,hs,out⟩ := lift_outer H u (skip_erase i)
  refine ⟨mul (shorten X i) s,?_,fun f h => unchanged hs f h out⟩
  intro h
  have l := left_le (asSec h) X.len (Nat.le_refl _)
  have e := Nat.le_trans l ((shorten X i).outer.bound _ _)
  change X.len ≤ X.len - 1 at e
  have := i.isLt
  omega

theorem changed_col {t : Hom X X} (ne : t ≠ unit X) (eo : t.outer = Arrow.ident X.len) :
    ∃ (i : Fin X.len) (a : Cross t.outer i i), t.inner i i a ≠ C.unit (X.slot i) := by
  apply Classical.byContradiction
  intro same
  apply ne
  apply Hom.ext eo
  intro i j u v
  obtain rfl := cross_id (i := i) (j := j) v
  exact Classical.byContradiction (fun h => same ⟨i,u,h⟩)

theorem fixed_col {t : Hom X X} {i} (a : Cross t.outer i i)
    {f : Hom X Z} (h : mul t f = f) {k} (b : Cross f.outer i k) :
    C.mul (t.inner i i a) (f.inner i k b) = f.inner i k b :=
  (component t f i i k a b (compose_cross a b)).symm.trans
    (inner_eq h i k (compose_cross a b) b)

theorem change_one {i : Fin X.len} {r : C.hom (X.slot i) (X.slot i)}
    (ne : r ≠ C.unit _) :
    ∃ t : Hom X X, t ≠ unit X ∧ ∀ {Z : Shape C} (f : Hom X Z),
      (∀ k (b : Cross f.outer i k), C.mul r (f.inner i k b) = f.inner i k b) → mul t f = f := by
  let d := fun j : Fin X.len => if h : i = j then h ▸ r else C.unit (X.slot j)
  have di : d i = r := by simp [d]
  refine ⟨cols d,?_,?_⟩
  · intro h
    apply ne
    exact di.symm.trans (inner_eq h i i (self _) (self _))
  intro Z f e
  refine Hom.ext rfl ?_
  intro j k u v
  refine (component _ _ j j k (self _) v u).trans ?_
  change C.mul (d j) (f.inner j k v) = _
  by_cases eq : i = j
  · subst j
    rw [di]
    exact e k v
  · simp only [d,dite_eq_right eq]
    exact C.left _

include H K in
theorem extend {e : Hom X Y} (he : Inert S e) (r : Hom X X) (ne : r ≠ unit X) :
    ∃ t : Hom Y Y, t ≠ unit Y ∧ ∀ {Z : Shape C} (f : Hom Y Z),
      mul r (mul e f) = mul e f → mul t f = f := by
  by_cases eo : r.outer = Arrow.ident X.len
  · obtain ⟨i,a,d⟩ := changed_col ne eo
    obtain ⟨j,b⟩ := Support.Ordinal.covers he.1 i
    obtain ⟨t,ht,m⟩ := K.extend _ (he.2 _ _ b) _ d
    obtain ⟨u,hu,k⟩ := change_one (X := Y) (i := j) ht
    refine ⟨u,hu,?_⟩
    intro Z f h
    apply k
    intro l c
    apply m
    have eq := fixed_col a h (compose_cross b c)
    erw [component e f i j l b c (compose_cross b c)] at eq
    exact eq
  · obtain ⟨i,a⟩ := repeat_slot _ eo
    obtain ⟨j,b⟩ := Support.Ordinal.covers he.1 i
    obtain ⟨t,ht,m⟩ := erase_fixed (X := Y) H j
    exact ⟨t,ht,fun f h => m f ((joint_slot he.1 b).mp (fixed_joint a h))⟩

def susp (x : C.Obj) : Shape C := ⟨1,fun _ => x⟩

theorem edge_unique (j : Fin n) {i : Fin 1} {k : Fin n}
    (h : Cross (Arrow.shift j.val j.isLt) i k) : j = k := by
  apply Fin.ext
  have := Support.Ordinal.pos (f := Arrow.shift j.val j.isLt) (fun _ _ => rfl) h
  change k.val = j.val + i.val at this
  omega

def edge {x : C.Obj} (j : Fin X.len) (e : C.hom x (X.slot j)) : Hom (susp x) X where
  outer := Arrow.shift j.val j.isLt
  inner _ _ h := edge_unique j h ▸ e

theorem hit_edge {x : C.Obj} (j : Fin X.len) (e : C.hom x (X.slot j)) :
    Cross (edge (X := X) j e).outer (0 : Fin 1) j := ⟨Nat.le_refl _,Nat.lt_succ_self _⟩

theorem edge_inert {x : C.Obj} {j : Fin X.len} {e : C.hom x (X.slot j)}
    (h : S.inert e) : Inert S (edge (X := X) j e) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro i k u
  obtain rfl := edge_unique j u
  exact h

theorem edge_globe {x : C.Obj} (h : S.globe x) :
    Globe S (susp x) := ⟨Nat.le_refl _,fun _ => h⟩

include H K in
theorem detect (t : Hom X X) (ne : t ≠ unit X) :
    ∃ (G : Shape C) (i : Hom G X) (r : Hom G G), Globe S G ∧ Inert S i ∧ r ≠ unit G ∧
      ∀ {Z : Shape C} (f : Hom X Z), mul t f = f → mul r (mul i f) = mul i f := by
  by_cases eo : t.outer = Arrow.ident X.len
  · obtain ⟨j,a,d⟩ := changed_col ne eo
    obtain ⟨x,e,u,hx,he,hu,m⟩ := K.detect _ d
    obtain ⟨r,hr,k⟩ := change_one (X := susp x) (i := (0 : Fin 1)) hu
    refine ⟨_,edge (X := X) j e,r,edge_globe hx,edge_inert he,hr,?_⟩
    intro Z f h
    apply k
    intro l b
    obtain ⟨v,p,q⟩ := split_cross (f := (edge (X := X) j e).outer) (g := f.outer) b
    obtain rfl := edge_unique j p
    erw [component _ _ _ _ _ p q b]
    exact m _ (fixed_col a h q)
  · obtain ⟨j,a⟩ := repeat_slot _ eo
    obtain ⟨x,e,hx,he⟩ := K.point (X.slot j)
    obtain ⟨r,hr,k⟩ := erase_fixed (X := susp x) H (0 : Fin 1)
    exact ⟨_,edge (X := X) j e,r,edge_globe hx,edge_inert he,hr,fun f h =>
      k (mul _ f) ((joint_slot (edge_inert he).1 (hit_edge j e)).mpr (fixed_joint a h))⟩

end WeakUnits.Theta.Collapse.Wreath

namespace WeakUnits.Theta.Collapse

theorem wreathCells {C : Cat} {S : Support C} (H : Collapse C S) (K : Cells S) :
    Cells (Support.wreathSystem S) where
  point X := by
    change Shape C at X
    refine ⟨horizontal C 0,Wreath.many _ _,⟨Nat.zero_le _,fun i => Fin.elim0 i⟩,?_,?_⟩
    · intro i hi
      have u : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      rfl
    · intro i
      exact Fin.elim0 i
  extend _ he r hr := Wreath.extend H K he r hr
  detect t ht := Wreath.detect H K t ht

theorem thetaCells (n : Nat) : Cells (Support.thetaSystem n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨(),(),trivial,trivial⟩,
      fun _ _ _ ne => False.elim (ne rfl), fun _ ne => False.elim (ne rfl)⟩
  | succ n ih => exact wreathCells (thetaClosed n) ih

/-- The entire collapse is preserved as soon as the dimension of every
nondegenerate globular cell is preserved. -/
theorem theta_preserves (n : Nat) {X : Site.SetPre (theta n)} {z} (a : X.obj z) :
    Preserves (X := X) (Support.thetaSystem n) a ↔
    ∀ {g} (f : (theta n).hom g z), (Support.thetaSystem n).globe g →
      Nondegenerate (Support.thetaSystem n) (Site.yo z) f →
        Nondegenerate (Support.thetaSystem n) X (X.res f a) :=
  preserves_iff (thetaClosed n) (thetaCells n)

end WeakUnits.Theta.Collapse
