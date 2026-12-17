module
public import WeakUnits.ThetaCollapse

@[expose] public section

/-!
# Sections of a wreath collapse

Every split epimorphism in the wreath category induces a split epimorphism
of ordinals and one in each traversed column. Conversely a section of the
ordinal map lifts, with arbitrary choices of sections in those columns.
On skipped columns we use connectedness of the lower category.
-/
namespace WeakUnits.Theta.Collapse.Wreath
open WeakUnits.Pasting Support.Wreath
variable {C : Cat} {S : Support C} (H : Collapse C S) {X Y Z : Shape C}
    {m n : Nat}

def Sec (s : Arrow n m) (p : Arrow m n) : Prop := s.comp p = Arrow.ident n

theorem back {s : Arrow n m} {p : Arrow m n} (h : Sec s p) (j) :
    ∃ i, Cross s j i ∧ Cross p i j :=
  split_cross (reindex h.symm (self j))

theorem hits {s : Arrow n m} {p : Arrow m n} (h : Sec s p)
    {i j} (e : Cross p i j) : Cross s j i := by
  obtain ⟨l,c,d⟩ := back h j
  obtain rfl := same_slot d e
  exact c

theorem unique_hit {s : Arrow n m} {p : Arrow m n} (h : Sec s p)
    {i j k} (e : Cross p i j) (d : Cross p i k) : j = k :=
  same_slot (hits h e) (hits h d)

theorem asSec {s : Hom Y X} {p : Hom X Y} (e : mul s p = unit Y) :
    Sec s.outer p.outer := congrArg Hom.outer e

theorem sec_inner {s : Hom Y X} {p : Hom X Y} (e : mul s p = unit Y)
    {i j} (d : Cross p.outer i j) :
    C.mul (s.inner j i (hits (asSec e) d)) (p.inner i j d) = C.unit _ :=
  (component s p j i j (hits (asSec e) d) d (compose_cross (hits (asSec e) d) d)).symm.trans
    (inner_eq e _ _ _ (self _))

theorem liftSec {p : Hom X Y} {u : Arrow Y.len X.len} (h : Sec u p.outer)
    (f : ∀ j i, Cross u j i → C.hom (Y.slot j) (X.slot i))
    (hf : ∀ i j (e : Cross p.outer i j), C.mul (f j i (hits h e)) (p.inner i j e) = C.unit _) :
    mul (⟨u,f⟩ : Hom Y X) p = unit Y := by
  refine Hom.ext h ?_
  intro j k a b
  obtain rfl := cross_id (i := j) (j := k) b
  obtain ⟨i,c,d⟩ := back h j
  exact (component _ _ _ _ _ c d a).trans (hf i j d)

include H in
theorem lift_outer {p : Hom X Y} (hp : Split (C := wreath C) p)
    {u : Arrow Y.len X.len} (h : Sec u p.outer) :
    ∃ s : Hom Y X, mul s p = unit Y ∧ s.outer = u := by
  classical
  obtain ⟨r,e⟩ := hp
  let f := fun j i (_ : Cross u j i) =>
    if d : Cross p.outer i j then r.inner j i (hits (asSec e) d)
    else Classical.choice (H.connected _ _)
  refine ⟨⟨u,f⟩,liftSec h f ?_,rfl⟩
  intro i j d
  simp only [f,dite_eq_left d]
  exact sec_inner e d

theorem vertex {s : Arrow n m} {p : Arrow m n} (h : Sec s p) (i) (hi : i ≤ m) :
    ∃ u, Sec u p ∧ u.atV _ (p.bound i hi) = i := by
  let f (j) (hj : j ≤ n) := if j = p.atV i hi then i else s.atV j hj
  have bound (j hj) : f j hj ≤ m := by unfold f; split; exact hi; exact s.bound _ _
  have ret (j hj) : p.atV _ (bound j hj) = j := by
    by_cases e : j = p.atV i hi
    · have eq (a) (ha : a ≤ m) (r : a = i) : p.atV a ha = j := by subst a; exact e.symm
      exact eq _ _ (ite_eq_left e)
    · have eq (a) (ha : a ≤ m) (r : a = s.atV j hj) : p.atV a ha = j := by
        subst a
        exact congrArg (fun t : Arrow n n => t.atV j hj) h
      exact eq _ _ (ite_eq_right e)
  refine ⟨⟨f,bound,?_⟩,Arrow.ext ret,ite_eq_left rfl⟩
  intro a b ha hb ab
  by_cases e : a = b
  · subst b; exact Nat.le_refl _
  apply Nat.le_of_not_gt
  intro lt
  have r := p.mono _ _ (bound b hb) (bound a ha) (Nat.le_of_lt lt)
  rw [ret,ret] at r
  exact e (Nat.le_antisymm ab r)

include H in
theorem outer_eq {p q : Hom X Y} (hp : Split (C := wreath C) p)
    (same : ∀ s, mul s p = unit Y ↔ mul s q = unit Y) : p.outer = q.outer := by
  obtain ⟨s,e⟩ := hp
  apply Arrow.ext
  intro i hi
  obtain ⟨u,hu,r⟩ := vertex (asSec (p := p) (s := s) e) i hi
  obtain ⟨t,a,rfl⟩ := lift_outer H ⟨s,e⟩ hu
  have k := asSec ((same t).mp a)
  have aux (l hl) (eq : l = i) : q.outer.atV l hl = q.outer.atV i hi := by subst l; rfl
  exact (congrArg (fun f : Arrow Y.len Y.len => f.atV _ (p.outer.bound i hi)) k).symm.trans
    (aux _ _ r)

theorem lift_inner {p : Hom X Y} (hp : Split (C := wreath C) p) {i j} (a : Cross p.outer i j)
    (v : C.hom (Y.slot j) (X.slot i)) (e : C.mul v (p.inner i j a) = C.unit _) :
    ∃ s : Hom Y X, ∃ h : mul s p = unit Y, s.inner j i (hits (asSec h) a) = v := by
  obtain ⟨t,h⟩ := hp
  have u := asSec (s := t) (p := p) h
  let f := fun (l : Fin Y.len) (k : Fin X.len) (c : Cross t.outer l k) =>
    if d : l = j ∧ k = i then d.1.symm ▸ d.2.symm ▸ v else t.inner l k c
  have use (c : Cross t.outer j i) : f j i c = v := by simp [f]
  refine ⟨⟨t.outer,f⟩,liftSec u f ?_,use _⟩
  intro k l d
  by_cases z : l = j ∧ k = i
  · obtain ⟨rfl,rfl⟩ := z
    exact (congrArg (fun w => C.mul w _) (use _)).trans e
  · simp only [f,dite_eq_right z]
    exact sec_inner h d

theorem detects {p q : Hom X Y} (hp : Split (C := wreath C) p)
    (same : ∀ s, mul s p = unit Y ↔ mul s q = unit Y)
    {i j} (a : Cross p.outer i j) (b : Cross q.outer i j)
    {v : C.hom (Y.slot j) (X.slot i)} (e : C.mul v (p.inner i j a) = C.unit _) :
    C.mul v (q.inner i j b) = C.unit _ := by
  obtain ⟨s,h,rfl⟩ := lift_inner hp a v e
  exact sec_inner ((same s).mp h) b

include H in
theorem sections {p q : Hom X Y} (hp : Split (C := wreath C) p) (hq : Split (C := wreath C) q)
    (same : ∀ s, mul s p = unit Y ↔ mul s q = unit Y) : p = q := by
  refine Hom.ext (outer_eq H hp same) ?_
  intro i j a b
  have split {p : Hom X Y} (h : Split (C := wreath C) p) (d : Cross p.outer i j) :
      Split (p.inner i j d) := by
    obtain ⟨s,e⟩ := h
    exact ⟨_,sec_inner e d⟩
  exact H.sections (split hp a) (split hq b)
    (fun _ => ⟨detects hp same a b,detects hq (fun s => (same s).symm) b a⟩)

theorem left_le {s : Arrow n m} {p : Arrow m n} (h : Sec s p) (i) (hi : i ≤ n) :
    i ≤ s.atV i hi := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hi' := Nat.le_of_lt (show i < n from hi)
    have k := ih hi'
    have e : p.atV _ (s.bound i hi') = i := congrArg (fun t : Arrow n n => t.atV i hi') h
    have t : p.atV _ (s.bound (i+1) hi) = i+1 :=
      congrArg (fun t : Arrow n n => t.atV (i+1) hi) h
    have a : s.atV i hi' < s.atV (i+1) hi := by
      apply Nat.lt_of_not_ge
      intro b
      have q := p.mono _ _ (s.bound (i+1) hi) (s.bound i hi') b
      omega
    omega

theorem right_le {s : Arrow n m} {p : Arrow m n} (h : Sec s p) (i) (hi : i ≤ m) :
    p.atV i hi ≤ i := by
  induction i with
  | zero =>
    have u := p.mono 0 _ hi (s.bound 0 (Nat.zero_le _)) (Nat.zero_le _)
    exact Nat.le_trans u (Nat.le_of_eq (congrArg (fun t : Arrow n n => t.atV 0 (Nat.zero_le _)) h))
  | succ i ih =>
    have hi' := Nat.le_of_lt (show i < m from hi)
    have k := ih hi'
    have t := p.bound (i+1) hi
    by_cases e : p.atV (i+1) hi ≤ i+1
    · exact e
    have ni : i+1 ≤ n := by omega
    have a := left_le h (i+1) ni
    exact Nat.le_trans (p.mono _ _ hi (s.bound (i+1) ni) a)
      (Nat.le_of_eq (congrArg (fun t : Arrow n n => t.atV (i+1) ni) h))

theorem split_id {s : Arrow m m} {p : Arrow m m} (h : Sec s p) : p = Arrow.ident m := by
  have strict (i) (hi : i < m) :
      s.atV i (Nat.le_of_lt hi) < s.atV (i+1) hi := by
    apply Nat.lt_of_not_ge
    intro b
    have r := p.mono _ _ (s.bound (i+1) hi) (s.bound i (Nat.le_of_lt hi)) b
    have e (j hj) : p.atV _ (s.bound j hj) = j :=
      congrArg (fun t : Arrow m m => t.atV j hj) h
    rw [e,e] at r
    omega
  have back' (i) (hi : i ≤ m) : s.atV i hi ≤ i := by
    induction h' : m-i generalizing i with
    | zero =>
      have := s.bound i hi
      omega
    | succ k ih =>
      have t : i < m := by omega
      have := ih (i+1) t (by omega)
      have := strict i t
      omega
  have same : s = Arrow.ident m := Arrow.ext fun i hi =>
    Nat.le_antisymm (back' i hi) (left_le h i hi)
  subst s
  exact h

include H in
theorem lower_bounds {f : Hom X Y} (hf : Split (C := wreath C) f) :
    Y.len ≤ X.len ∧ sum (weight S Y) Y.len ≤ sum (weight S X) X.len := by
  obtain ⟨s,e⟩ := hf
  have h := asSec (s := s) (p := f) e
  have le : Y.len ≤ X.len :=
    Nat.le_trans (left_le h _ (Nat.le_refl _)) (s.outer.last_le)
  have each (n) (hn : n ≤ Y.len) :
      sum (weight S Y) n ≤ sum (weight S X) (s.outer.atV n hn) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have lt : n < Y.len := hn
      have t := ih (Nat.le_of_lt lt)
      obtain ⟨i,c,d⟩ := back h ⟨n,lt⟩
      have before := Nat.le_trans t (sum_mono (weight S X) c.1)
      have term : weight S Y n ≤ weight S X i.val := by
        simp only [weight,dite_eq_left lt,dite_eq_left i.isLt]
        exact H.lower (f := f.inner i _ d) ⟨_,sec_inner e d⟩
      exact Nat.le_trans (Nat.add_le_add before term)
        (sum_mono (weight S X) (show i.val + 1 ≤ s.outer.atV (n+1) hn from c.2))
  exact ⟨le,Nat.le_trans (each _ (Nat.le_refl _)) (sum_mono _ s.outer.last_le)⟩

include H in
theorem lower {f : Hom X Y} (hf : Split (C := wreath C) f) : size S Y ≤ size S X :=
  Nat.add_le_add (lower_bounds H hf).1 (lower_bounds H hf).2

include H in
theorem rigid {f : Hom X Y} (hf : Split (C := wreath C) f) (eq : size S Y = size S X) :
    X = Y ∧ HEq f (unit X) := by
  obtain ⟨len,bound⟩ := lower_bounds H hf
  unfold size at eq
  have l : X.len = Y.len := by omega
  have total : sum (weight S Y) Y.len = sum (weight S X) X.len := by omega
  cases X with | mk m x =>
  cases Y with | mk n y =>
  change m = n at l
  subst n
  obtain ⟨s,e⟩ := hf
  have idp := split_id (p := f.outer) (s := s.outer) (asSec e)
  have cross (i : Fin m) := reindex idp.symm (self i)
  have each (i : Fin m) : Split (f.inner i i (cross i)) := ⟨_,sec_inner e _⟩
  have w (x : Fin m → C.Obj) (i : Fin m) : weight S ⟨m,x⟩ i.val = S.size (x i) :=
    dite_eq_left i.isLt
  have all : ∀ i, i < m → weight S ⟨m,y⟩ i ≤ weight S ⟨m,x⟩ i := by
    intro i hi
    exact Nat.le_trans (Nat.le_of_eq (w y ⟨i,hi⟩))
      (Nat.le_trans (H.lower (each ⟨i,hi⟩)) (Nat.le_of_eq (w x ⟨i,hi⟩).symm))
  have xy : x = y := by
    funext i
    have k := sum_strict all total i.val i.isLt
    rw [w,w] at k
    exact (H.rigid (each i) k).1
  subst y
  refine ⟨rfl,heq_of_eq (Hom.ext idp ?_)⟩
  intro i j a b
  obtain rfl := cross_id (i := i) (j := j) b
  exact eq_of_heq (H.rigid (each i) rfl).2

end WeakUnits.Theta.Collapse.Wreath
