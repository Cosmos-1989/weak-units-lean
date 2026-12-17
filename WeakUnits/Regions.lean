module
public import WeakUnits.Pairing

@[expose] public section

/-! # Event regions of an arbitrary family of lower factors -/
namespace WeakUnits.Cutting.Book
open Words Orders
variable {G C J : Type} {M : Model G C} {K : Book M} {a : C}
    {b : J → C} {P : J → Prop} {m : (J → C) → C}

abbrev Samples (K : Book M) (b : J → C) := ∀ i, K.Pair (b i)

def first (t : K.Samples b) := fun i => (t i).left
def last (t : K.Samples b) := fun i => (t i).right

/-- The index set may also contain positions outside a chosen interval.
Only active positions contribute. -/
structure Regions (K : Book M) (a : C) (b : J → C) (P : J → Prop)
    (m : (J → C) → C) where
  name : ∀ i, P i → K.E (b i) → K.E a
  full : ∀ x, ∃ i, ∃ h : P i, ∃ t, name i h t = x
  mono : ∀ i h x y, K.R (b i) x y → K.R a (name i h x) (name i h y)
  seq : ∀ t : K.Samples b, K.top.seq (m (first t)) (m (last t)) a
  mark : ∀ t : K.Samples b, ∀ i h x,
    (Pair.mark (K := K) ⟨_,_,seq t⟩) (name i h x) = (t i).mark x

namespace Regions
variable (U : K.Regions a b P m)

def join (t : K.Samples b) : K.Pair a := ⟨_,_,U.seq t⟩

theorem test (i : J) (v : K.Pair (b i)) :
    ∃ t : K.Samples b, t i = v ∧ ∀ j, i ≠ j → ∀ y, (t j).mark y = false := by
  classical
  let t (j : J) := if h : i = j then h ▸ v else (K.empty (b j)).choose
  exact ⟨t,by simp [t],fun j e => by simp only [t,dite_eq_right e]; exact (K.empty _).choose_spec⟩

theorem separate {i j} {h : P i} {k : P j} (x : K.E (b i)) (y : K.E (b j))
    (e : U.name i h x = U.name j k y) : i = j := by
  apply Classical.byContradiction
  intro d
  obtain ⟨v,u⟩ := K.full (b i)
  obtain ⟨t,r,z⟩ := test i v
  have p := U.mark t i h x
  rw [e,U.mark,r,u,z _ d] at p
  contradiction

theorem inj (i) (h : P i) : Function.Injective (U.name i h) := by
  intro x y e
  apply K.detect
  intro v
  obtain ⟨t,r,_⟩ := test i v
  rw [← r,← U.mark t i h x,← U.mark t i h y,e]

theorem order (i) (h : P i) (x y) :
    K.R a (U.name i h x) (U.name i h y) ↔ K.R (b i) x y := by
  refine ⟨fun e => ?_,U.mono _ _ _ _⟩
  obtain ⟨v,z⟩ := K.below y
  obtain ⟨t,r,_⟩ := test i v
  have p := (U.join t).ideal _ _ e
  change (Pair.mark (K := K) ⟨_,_,U.seq t⟩) _ = true →
    (Pair.mark (K := K) ⟨_,_,U.seq t⟩) _ = true at p
  rw [U.mark,U.mark,r] at p
  exact ((z x).mp (p ((z y).mpr (.inr rfl)))).resolve_right (by
    rintro rfl; exact (K.D a).irr _ e)

theorem apart {i j} (h : P i) (k : P j) (ne : i ≠ j) (x y) :
    ¬ K.R a (U.name i h x) (U.name j k y) := by
  intro e
  obtain ⟨v,u⟩ := K.full (b j)
  obtain ⟨t,r,z⟩ := test j v
  have p := (U.join t).ideal _ _ e
  dsimp only [join] at p
  rw [U.mark,U.mark,r,u,z i (Ne.symm ne)] at p
  exact Bool.false_ne_true (p rfl)

theorem slice (v : K.Pair a) (i) (h : P i) :
    ∃ u : K.Pair (b i), ∀ x, u.mark x = v.mark (U.name i h x) := by
  obtain ⟨u,e⟩ := K.realizes (a := b i) (p := v.mark ∘ U.name i h)
    (fun x y r => v.ideal _ _ (U.mono i h x y r))
  exact ⟨u,congrFun e⟩

theorem onto (v : K.Pair a) : ∃ t, U.join t = v := by
  classical
  let t (i : J) :=
    if h : P i then (U.slice v i h).choose else (K.empty (b i)).choose
  refine ⟨t,Pair.inj (funext fun e => ?_)⟩
  obtain ⟨i,h,x,rfl⟩ := U.full e
  exact (U.mark t i h x).trans (by
    simp only [t,dite_eq_left h]; exact (U.slice v i h).choose_spec x)

theorem unique (V : K.Regions a b P m) (i) (h : P i) : U.name i h = V.name i h := by
  funext x
  apply K.detect
  intro v
  obtain ⟨t,rfl⟩ := U.onto v
  exact (U.mark t i h x).trans (V.mark t i h x).symm

def occ (i : J) (x : K.E a) := ∃ h, ∃ y, U.name i h y = x

def frame (i : J) (h : P i) : Frame (K.R (b i)) (K.R a) (U.occ i) where
  name := U.name i h
  inj := U.inj i h
  range _ := ⟨fun ⟨_,y,e⟩ => ⟨y,e⟩,fun ⟨y,e⟩ => ⟨h,y,e⟩⟩
  order := U.order i h

end Regions
end WeakUnits.Cutting.Book
