module
public import WeakUnits.ThetaCollapseSplit

@[expose] public section

/-!
# Deleting a lowered generating globe

A nonidentity endomorphism of an ordinal must repeat a position. Delete
the corresponding source column and use a monotone section of this
collapse. If the outer map is the identity, a nonidentity component
instead supplies the smaller quotient. Iterating the construction proves
the hypotheses for Eilenberg–Zilber decomposition on Θₙ.
-/

namespace WeakUnits.Theta.Collapse.Wreath
open WeakUnits.Pasting Support.Wreath
variable {C : Cat} {S : Support C} (H : Collapse C S) {X Y : Shape C} {n : Nat}

theorem repeat_slot (f : Arrow n n) (h : f ≠ Arrow.ident n) :
    ∃ i : Fin n, f.atV i.val (Nat.le_of_lt i.isLt) = f.atV (i.val+1) i.isLt := by
  apply Classical.byContradiction
  intro e
  have strict (i) (hi : i < n) : f.atV i (Nat.le_of_lt hi) < f.atV (i+1) hi :=
    Nat.lt_of_le_of_ne (f.mono _ _ _ _ (Nat.le_succ i)) (fun eq => e ⟨⟨i,hi⟩,eq⟩)
  have low (i) (hi : i ≤ n) : i ≤ f.atV i hi := by
    induction i with
    | zero => omega
    | succ i ih =>
      have u := ih (Nat.le_of_lt (show i < n from hi))
      have := strict i hi
      omega
  have high (i) (hi : i ≤ n) : f.atV i hi ≤ i := by
    induction h' : n-i generalizing i with
    | zero => have := f.bound i hi; omega
    | succ k ih =>
      have p : i < n := by omega
      have := ih (i+1) p (by omega)
      have := strict i p
      omega
  exact h (Arrow.ext fun i hi => Nat.le_antisymm (high i hi) (low i hi))

/-- Delete the slot i, retaining the first of its two adjacent vertices. -/
def erase (i : Fin n) : Arrow n (n-1) where
  atV j _ := if j ≤ i.val then j else j-1
  bound j h := by split <;> omega
  mono j k hj hk le := by split <;> (try split) <;> omega

def skip (i : Fin n) : Arrow (n-1) n where
  atV j _ := if j ≤ i.val then j else j+1
  bound j h := by split <;> omega
  mono j k hj hk le := by split <;> (try split) <;> omega

theorem skip_erase (i : Fin n) : Sec (skip i) (erase i) := by
  apply Arrow.ext
  intro j h
  simp only [Arrow.comp,erase,skip,Arrow.ident]
  split <;> (try split) <;> omega

theorem preserve_outer {m : Nat} (f : Arrow n m) (i : Fin n)
    (e : f.atV i.val (Nat.le_of_lt i.isLt) = f.atV (i.val+1) i.isLt) :
    ((erase i).comp (skip i)).comp f = f := by
  apply Arrow.ext
  intro j hj
  have pos : ((erase i).comp (skip i)).atV j hj = j ∨
      (((erase i).comp (skip i)).atV j hj = i.val ∧ j = i.val+1) := by
    simp only [Arrow.comp,erase,skip]
    split <;> (try split) <;> omega
  have eq {u v hu hv} (h : u = v) : f.atV u hu = f.atV v hv := by subst u; rfl
  rcases pos with r | ⟨a,b⟩
  · exact eq r
  · exact (eq a).trans (e.trans (eq b.symm))

/-- The unique position in the uncollapsed word above a retained slot. -/
noncomputable def old (i : Fin n) (j : Fin (n-1)) := Classical.choose (back (skip_erase i) j)

theorem live (i : Fin n) (j : Fin (n-1)) : Cross (skip i) j (old i j) ∧
    Cross (erase i) (old i j) j := Classical.choose_spec (back (skip_erase i) j)

noncomputable def shorter (X : Shape C) (i : Fin X.len) : Shape C :=
  ⟨X.len-1, fun j => X.slot (old i j)⟩

noncomputable def shorten (X : Shape C) (i : Fin X.len) : Hom X (shorter X i) where
  outer := erase i
  inner _ j h := (same_slot (live i j).2 h) ▸ C.unit (X.slot (old i j))

include H in
theorem split_shorten (X : Shape C) (i : Fin X.len) :
    Split (C := wreath C) (shorten X i) := by
  classical
  let γ := fun (j : Fin (X.len-1)) (k : Fin X.len) (_ : Cross (skip i) j k) =>
    if d : old i j = k then d ▸ C.unit (X.slot (old i j))
    else Classical.choice (H.connected (X.slot (old i j)) (X.slot k))
  refine ⟨⟨skip i,γ⟩,liftSec (p := shorten X i) (skip_erase i) γ ?_⟩
  intro k j e
  obtain rfl := same_slot (live i j).2 e
  have eq (h : Cross (skip i) j (old i j)) :
      γ j (old i j) h = C.unit (X.slot (old i j)) := by simp [γ]
  erw [eq (live i j).1]
  exact C.left _

theorem unchanged {Z : Shape C} {i : Fin X.len} {s : Hom (shorter X i) X}
    (sec : mul s (shorten X i) = unit _) (f : Hom X Z)
    (e : f.outer.atV i.val (Nat.le_of_lt i.isLt) = f.outer.atV (i.val+1) i.isLt)
    (out : s.outer = skip i) :
    mul (mul (shorten X i) s) f = f := by
  have same : (mul (shorten X i) s).outer.comp f.outer = f.outer := by
    change ((erase i).comp s.outer).comp f.outer = _
    rw [out]
    exact preserve_outer _ _ e
  refine Hom.ext same ?_
  intro k l h a
  obtain ⟨u,b,c⟩ := split_cross (f := (mul (shorten X i) s).outer) (g := f.outer) h
  obtain ⟨j,r,t⟩ := split_cross (f := (shorten X i).outer) (g := s.outer) b
  obtain rfl := same_slot c a
  obtain rfl := same_slot (live i j).2 r
  have inv := sec_inner sec r
  have id : s.inner j (old i j) t = C.unit (X.slot (old i j)) :=
    (C.right _).symm.trans inv
  have comp := component (shorten X i) s _ _ _ r t b
  rw [id] at comp
  exact (component _ _ _ _ _ b c h).trans
    ((congrArg (fun q => C.mul q _) (comp.trans (C.left _))).trans (C.left _))

include H in
theorem outer_drop (f : Hom X X) (h : f.outer ≠ Arrow.ident X.len) :
    ∃ (Y : Shape C) (p : Hom X Y) (q : Hom Y X),
      Split (C := wreath C) p ∧ size S Y < size S X ∧ mul p q = f := by
  obtain ⟨i,e⟩ := repeat_slot _ h
  have u := split_shorten H X i
  obtain ⟨s,hs,out⟩ := lift_outer H u (skip_erase i)
  refine ⟨_,shorten X i,mul s f,u,?_,?_⟩
  · apply Nat.lt_of_le_of_ne (lower H u)
    intro eq
    have l := congrArg Shape.len (rigid H u eq).1
    change X.len = X.len - 1 at l
    have := i.isLt
    omega
  · rw [← assoc]
    exact unchanged hs f e out

def cols {a b : Fin n → C.Obj} (f : ∀ i, C.hom (a i) (b i)) :
    Hom (⟨n,a⟩ : Shape C) ⟨n,b⟩ where
  outer := Arrow.ident n
  inner i _ h := (cross_id h) ▸ f i

theorem cols_eq {a b : Fin n → C.Obj} (f : ∀ i, C.hom (a i) (b i))
    {g : Hom (⟨n,a⟩ : Shape C) ⟨n,b⟩} (eo : g.outer = Arrow.ident n)
    (e : ∀ i (p : Cross g.outer i i), f i = g.inner i i p) :
    cols f = g := by
  refine Hom.ext eo.symm ?_
  intro i j h k
  obtain rfl := cross_id (i := i) (j := j) h
  exact e i k

theorem cols_mul {a b c : Fin n → C.Obj} (p : ∀ i, C.hom (a i) (b i))
    (q : ∀ i, C.hom (b i) (c i)) :
    mul (cols p) (cols q) = cols (fun i => C.mul (p i) (q i)) := by
  symm
  apply cols_eq _ rfl
  intro i h
  exact (component (cols p) (cols q) i i i (self _) (self _) h).symm

include H in
theorem inner_drop (f : Hom X X) (h : f ≠ unit X) (eo : f.outer = Arrow.ident X.len) :
    ∃ (Y : Shape C) (p : Hom X Y) (q : Hom Y X),
      Split (C := wreath C) p ∧ size S Y < size S X ∧ mul p q = f := by
  have p (i : Fin X.len) := reindex eo.symm (self i)
  have diff : ∃ i, f.inner i i (p i) ≠ C.unit (X.slot i) := by
    apply Classical.byContradiction
    intro same
    apply h
    apply Hom.ext eo
    intro i j u v
    obtain rfl := cross_id (i := i) (j := j) v
    exact Classical.byContradiction (fun t => same ⟨i,t⟩)
  obtain ⟨i,k⟩ := diff
  have each (j : Fin X.len) :
      ∃ (z : C.Obj) (a : C.hom (X.slot j) z) (b : C.hom z (X.slot j)),
        Split a ∧ (j = i → S.size z < S.size (X.slot j)) ∧ C.mul a b = f.inner j j (p j) := by
    by_cases e : j = i
    · subst j
      obtain ⟨z,a,b,d,t,r⟩ := H.drop _ k
      exact ⟨z,a,b,d,fun _ => t,r⟩
    · exact ⟨_,C.unit _,_,⟨C.unit _,C.left _⟩,(fun eq => False.elim (e eq)),C.left _⟩
  let y := fun j => Classical.choose (each j)
  let a := fun j => Classical.choose (Classical.choose_spec (each j))
  let b := fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (each j)))
  have fact (j) : Split (a j) ∧ (j = i → S.size (y j) < S.size (X.slot j)) ∧
      C.mul (a j) (b j) = f.inner j j (p j) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (each j)))
  let Y : Shape C := ⟨X.len,y⟩
  let s := fun j => Classical.choose (fact j).1
  have u : Split (C := wreath C) (cols a) := by
    refine ⟨cols s,?_⟩
    change mul (cols s) (cols a) = unit Y
    rw [cols_mul]
    exact cols_eq _ rfl (fun j _ => Classical.choose_spec (fact j).1)
  refine ⟨Y,cols a,cols b,u,?_,?_⟩
  · apply Nat.lt_of_le_of_ne (lower H u)
    intro eq
    have identical : X = Y := (rigid H u eq).1
    have help {m : Nat} (x y : Fin m → C.Obj)
        (e : (⟨m,x⟩ : Shape C) = ⟨m,y⟩) : x = y := (Shape.mk.inj e).2 |> eq_of_heq
    have sy := congrFun (help X.slot y identical) i
    exact Nat.ne_of_lt ((fact i).2.1 rfl) (congrArg _ sy.symm)
  · rw [cols_mul]
    exact cols_eq _ eo (fun j _ => (fact j).2.2)

def many {C : Cat} (x y : Shape C) : Hom x y where
  outer := {
    atV _ _ := 0
    bound _ _ := Nat.zero_le _
    mono _ _ _ _ _ := Nat.le_refl _ }
  inner _ _ h := False.elim (Nat.not_lt_zero _ h.2)

end WeakUnits.Theta.Collapse.Wreath

namespace WeakUnits.Theta.Collapse
open WeakUnits.Pasting
variable {C : Cat} {S : Support C}

theorem wreathClosed (H : Collapse C S) : Collapse (wreath C) (Support.wreathSystem S) where
  connected x y := ⟨Wreath.many x y⟩
  lower := Wreath.lower H
  rigid := Wreath.rigid H
  drop := by
    intro x f h
    by_cases e : (Hom.outer f) = Arrow.ident (Shape.len x)
    · exact Wreath.inner_drop H f h e
    · exact Wreath.outer_drop H f e
  sections := Wreath.sections H

theorem thetaClosed (n : Nat) : Collapse (theta n) (Support.thetaSystem n) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => ⟨()⟩,fun _ => Nat.le_refl _,fun _ _ => ⟨rfl,HEq.rfl⟩,
      fun _ h => (h rfl).elim, fun _ _ _ => rfl⟩
  | succ _ ih => exact wreathClosed ih

end WeakUnits.Theta.Collapse
