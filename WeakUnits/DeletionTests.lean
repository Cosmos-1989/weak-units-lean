module
public import WeakUnits.GlobularReductions
public import WeakUnits.DeletionDiamond

@[expose] public section

/-! # Intrinsic description of the elementary deletion sequences -/
namespace WeakUnits.Theta.GlobularTest
open Site
variable {C : Cat} {S : Support C} {n : Nat} {X : SetPre (theta n)}

/-- A single rank drop at a maximal generating globe, carrying the other
generators to embedded globes and equating the two immediate sides. -/
def SingleDeletion (S : Support C) {x y g}
    (i : C.hom g x) (p : C.hom x y) : Prop :=
  S.globe g ∧ S.inert i ∧
  (∀ {t} (j : C.hom t x), S.globe t → S.inert j → ∀ f, C.mul f j = i → S.size t ≤ S.size g) ∧
  Split p ∧ S.size x = S.size y + 1 ∧ Drops S (yo y) (C.mul i p) ∧
  (∀ {t} (j : C.hom t x), S.globe t → S.inert j → ¬ (t = g ∧ HEq j i) → S.inert (C.mul j p)) ∧
  ∀ {t} (q : C.hom g t) (l r : C.hom t g), S.size g = S.size t + 1 →
    C.mul l q = C.unit t → C.mul r q = C.unit t → C.mul l (C.mul i p) = C.mul r (C.mul i p)

/-- Intermediate labels and the number of elementary degeneracies. -/
inductive Deletions (S : Support C) (X : SetPre C) :
    {x y : C.Obj} → X.obj x → C.hom x y → X.obj y → Nat → Prop
  | stop {x : C.Obj} (a : X.obj x) (h : KeepsGenerators S X a) :
      Deletions S X a (C.unit x) a 0
  | step {x y z g : C.Obj} {a : X.obj x} {b : X.obj y} {c : X.obj z}
      {p : C.hom x y} {q : C.hom y z} {k : Nat} (i : C.hom g x)
      (s : SingleDeletion S i p) (h : Drops S X (X.res i a)) (e : X.res p b = a)
      (t : Deletions S X b q c k) : Deletions S X a (C.mul p q) c (k+1)

def DeletionTest (S : Support C) : Prop :=
  (∀ {x y} (p : C.hom x y), Split p →
    Deletions S (yo y) p p (C.unit y) (S.size x - S.size y)) ∧
  (∀ (X : SetPre C), ReductionTest S X → ∀ {x y} (a : X.obj x) (p : C.hom x y) (b : X.obj y),
    Split p → KeepsGenerators S X b → X.res p b = a →
      Deletions S X a p b (S.size x - S.size y)) ∧
  ∀ {x y z g w} (i : C.hom g x) (j : C.hom w x) (p : C.hom x y) (q : C.hom x z),
    SingleDeletion S i p → SingleDeletion S j q → ¬ (g = w ∧ HEq i j) →
    ∃ (t : C.Obj) (r : C.hom y t) (s : C.hom z t),
      SingleDeletion S (C.mul j p) r ∧ SingleDeletion S (C.mul i q) s ∧ C.mul p r = C.mul q s

open Dimension Dimension.Quotients

theorem single {g x y : (theta n).Obj} {i : (theta n).hom g x} {p : (theta n).hom x y}
    (hg : (Support.thetaSystem n).globe g) (hi : (Support.thetaSystem n).inert i)
    (h : Removes i p) : SingleDeletion (Support.thetaSystem n) i p :=
  ⟨hg,hi,is_terminal_generator h hg hi,h.split,h.rank,
    (drops_iff _ hg).mpr h.lost,remains h,identify h hg⟩

theorem read_single {g x y : (theta n).Obj} {i : (theta n).hom g x} {p : (theta n).hom x y}
    (h : SingleDeletion (Support.thetaSystem n) i p) : Removes i p := by
  obtain ⟨hg,hi,_,hp,s,l,_,_⟩ := h
  obtain ⟨w,j,_,_,_,r⟩ := length_one hp s
  obtain ⟨rfl,e⟩ := r.only i hg hi ((drops_iff _ hg).mp l)
  cases eq_of_heq e
  exact r

theorem deletion_chain {x y : (theta n).Obj} {a : X.obj x} {p : (theta n).hom x y}
    {b : X.obj y} {k : Nat} (h : Sequence X a p b k) :
    Deletions (Support.thetaSystem n) X a p b k := by
  induction h with
  | stop a t => exact .stop a ((keeps_iff _).mpr t)
  | step i hg hi _ e r l _ ih => exact .step i (single hg hi r) ((drops_iff _ hg).mpr e) l ih

end WeakUnits.Theta.GlobularTest
