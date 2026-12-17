module
public import WeakUnits.ThetaSupport

@[expose] public section

/-!
# Active–inert factorization for every Θₙ

The image consists of the outer interval traversed by the map, and in
each of its positions the image of the unique corresponding inner map.
For the lifting property, every slot in the lower left object has a
unique preimage interval along the active map, while every slot in the
upper right object has a unique target along the inert map. Thus the
diagonal reduces slot by slot to a lifting problem one level down.
-/
namespace WeakUnits.Theta.Support
open WeakUnits.Pasting
namespace Ordinal
variable {m n k l : Nat}

def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n

def Inert (f : Arrow m n) : Prop := ∀ i h, f.atV i h = f.first + i

theorem active_id (m) : Active (Arrow.ident m) := ⟨rfl,rfl⟩
theorem inert_id (m) : Inert (Arrow.ident m) := fun _ _ => (Nat.zero_add _).symm

theorem active_mul {f : Arrow m n} {g : Arrow n k} (hf : Active f) (hg : Active g) :
    Active (f.comp g) := by
  have eq {p q} (h : p = q) (hp : p ≤ n) (hq : q ≤ n) : g.atV p hp = g.atV q hq := by
    subst q; rfl
  exact ⟨(eq hf.1 _ _).trans hg.1,(eq hf.2 _ _).trans hg.2⟩

theorem inert_mul {f : Arrow m n} {g : Arrow n k} (hf : Inert f) (hg : Inert g) :
    Inert (f.comp g) := by
  intro i hi
  change g.atV _ (f.bound i hi) = g.atV _ (f.bound 0 _) + i
  rw [hg,hg,hf i hi]
  exact (Nat.add_assoc _ _ _).symm

theorem inert_cancel {f : Arrow m n} {g : Arrow n k} (hg : Inert g) (h : Inert (f.comp g)) :
    Inert f := by
  intro i hi
  have e := h i hi
  change g.atV _ (f.bound i hi) = g.atV _ (f.bound 0 _) + i at e
  rw [hg,hg,Nat.add_assoc] at e
  exact Nat.add_left_cancel e

theorem mono {g : Arrow n k} (hg : Inert g) {a b : Arrow m n} (e : a.comp g = b.comp g) :
    a = b := by
  apply Arrow.ext
  intro i hi
  have t : g.atV _ (a.bound i hi) = g.atV _ (b.bound i hi) :=
    congrArg (fun x => x.atV i hi) e
  rw [hg,hg] at t
  exact Nat.add_left_cancel t

theorem onto {f : Arrow m n} (hf : Active f) (j : Fin n) : ∃ i, Cross f i j := by
  obtain ⟨i,_,_,e⟩ := slot_exists (g := f) j 0 m (Nat.zero_le _) (Nat.le_refl _)
    (show f.first ≤ j.val by rw [hf.1]; omega) (show j.val < f.last by rw [hf.2]; exact j.isLt)
  exact ⟨i,e⟩

theorem covers {f : Arrow m n} (hf : Inert f) (i : Fin m) : ∃ j, Cross f i j := by
  have h := f.bound (i.val + 1) i.isLt
  rw [hf] at h
  refine ⟨⟨f.first + i.val,by omega⟩,?_,?_⟩
  · exact Nat.le_of_eq (hf _ _)
  · rw [hf]; exact Nat.lt_succ_self _

theorem pos {f : Arrow m n} (hf : Inert f) {i j} (e : Cross f i j) :
    j.val = f.first + i.val := by
  obtain ⟨a,b⟩ := e
  rw [hf] at a b
  omega

theorem lift {a : Arrow m n} {b : Arrow k l} {f : Arrow m k} {g : Arrow n l}
    (ha : Active a) (hb : Inert b) (h : f.comp b = a.comp g) :
    ∃ d, a.comp d = f ∧ d.comp b = g := by
  have low : b.first ≤ g.first := by
    have e : (f.comp b).first = (a.comp g).first := congrArg Arrow.first h
    have e' : (a.comp g).first = g.first := by
        have eq {p q} (H : p = q) (hp : p ≤ n) (hq : q ≤ n) : g.atV p hp = g.atV q hq := by
          subst q; rfl
        exact eq ha.1 _ _
    rw [← e',← e]
    exact b.low _ _
  have high : g.last ≤ b.first + k := by
    have eq {p q} (H : p = q) (hp : p ≤ n) (hq : q ≤ n) : g.atV p hp = g.atV q hq := by
      subst q; rfl
    have e : (a.comp g).last = g.last := eq ha.2 _ _
    rw [← e,← h]
    exact Nat.le_trans (b.high _ _) (Nat.le_of_eq (hb k _))
  let d : Arrow n k := {
    atV i hi := g.atV i hi - b.first
    bound i hi := by have := g.high i hi; omega
    mono i j hi hj e := Nat.sub_le_sub_right (g.mono i j hi hj e) _ }
  have db : d.comp b = g := by
    apply Arrow.ext
    intro i hi
    exact (hb _ (d.bound i hi)).trans (Nat.add_sub_of_le (Nat.le_trans low (g.low i hi)))
  refine ⟨d,mono hb ?_,db⟩
  exact (congrArg (Arrow.comp a) db).trans h.symm

end Ordinal

namespace Wreath
variable {C : Cat} (S : Support C) {X Y Z T : Shape C}

def Active (f : Hom X Y) : Prop :=
  Ordinal.Active f.outer ∧ ∀ i j h, S.active (f.inner i j h)

def Inert (f : Hom X Y) : Prop :=
  Ordinal.Inert f.outer ∧ ∀ i j h, S.inert (f.inner i j h)

theorem active_id (X : Shape C) : Active S (unit X) := by
  refine ⟨Ordinal.active_id _,?_⟩
  intro i j h
  obtain rfl := cross_id (i := i) (j := j) h
  exact S.active_id _

theorem inert_id (X : Shape C) : Inert S (unit X) := by
  refine ⟨Ordinal.inert_id _,?_⟩
  intro i j h
  obtain rfl := cross_id (i := i) (j := j) h
  exact S.inert_id _

theorem active_mul {a : Hom X Y} {b : Hom Y Z} (ha : Active S a) (hb : Active S b) :
    Active S (mul a b) := by
  refine ⟨Ordinal.active_mul ha.1 hb.1,?_⟩
  intro i k h
  obtain ⟨j,p,q⟩ := split_cross (f := a.outer) (g := b.outer) h
  rw [component a b i j k p q]
  exact S.active_mul (ha.2 _ _ _) (hb.2 _ _ _)

theorem inert_mul {a : Hom X Y} {b : Hom Y Z} (ha : Inert S a) (hb : Inert S b) :
    Inert S (mul a b) := by
  refine ⟨Ordinal.inert_mul ha.1 hb.1,?_⟩
  intro i k h
  obtain ⟨j,p,q⟩ := split_cross (f := a.outer) (g := b.outer) h
  rw [component a b i j k p q]
  exact S.inert_mul (ha.2 _ _ _) (hb.2 _ _ _)

theorem inert_cancel {a : Hom X Y} {b : Hom Y Z} (hb : Inert S b) (h : Inert S (mul a b)) :
    Inert S a := by
  refine ⟨Ordinal.inert_cancel hb.1 h.1,?_⟩
  intro i j p
  obtain ⟨k,q⟩ := Ordinal.covers hb.1 j
  have e := h.2 i k (compose_cross p q)
  erw [component a b i j k p q (compose_cross p q)] at e
  exact S.inert_cancel (hb.2 _ _ q) e

theorem inner_eq {a b : Hom X Y} (e : a = b) (i j) (h : Cross a.outer i j)
    (k : Cross b.outer i j) : a.inner i j h = b.inner i j k := by subst b; rfl

theorem mono {b : Hom Y Z} (hb : Inert S b) {a a' : Hom X Y} (e : mul a b = mul a' b) :
    a = a' := by
  refine Hom.ext (Ordinal.mono hb.1 (congrArg Hom.outer e)) ?_
  intro i j p p'
  obtain ⟨k,q⟩ := Ordinal.covers hb.1 j
  apply S.mono (hb.2 _ _ q)
  exact (component a b i j k p q (compose_cross p q)).symm.trans
    ((inner_eq e _ _ _ (compose_cross p' q)).trans (component a' b i j k p' q _))

theorem reindex {m n} {f g : Arrow m n} (e : f = g) {i j} (p : Cross f i j) :
    Cross g i j := by subst g; exact p

theorem lift {a : Hom X Y} {b : Hom Z T} (ha : Active S a) (hb : Inert S b)
    {f : Hom X Z} {g : Hom Y T} (e : mul f b = mul a g) :
    ∃ d, mul a d = f ∧ mul d b = g := by
  obtain ⟨u,p,q⟩ := Ordinal.lift ha.1 hb.1
    (f := f.outer) (g := g.outer) (congrArg Hom.outer e)
  have each (j : Fin Y.len) (k : Fin Z.len) (c : Cross u j k) :
      ∃ d : C.hom (Y.slot j) (Z.slot k), ∀ l (t : Cross b.outer k l),
        C.mul d (b.inner k l t) = g.inner j l (reindex q (compose_cross c t)) := by
    obtain ⟨i,r⟩ := Ordinal.onto ha.1 j
    obtain ⟨l,t⟩ := Ordinal.covers hb.1 k
    have m := reindex p (compose_cross r c)
    have n := reindex q (compose_cross c t)
    have eq := inner_eq e i l (compose_cross m t) (compose_cross r n)
    erw [component f b i k l m t,component a g i j l r n] at eq
    obtain ⟨d,_,db⟩ := S.lift (ha.2 i j r) (hb.2 k l t) eq
    refine ⟨d,?_⟩
    intro l' t'
    have same : l' = l := Fin.ext ((Ordinal.pos hb.1 t').trans (Ordinal.pos hb.1 t).symm)
    subst l'
    exact db
  let d : Hom Y Z := ⟨u,fun j k c => Classical.choose (each j k c)⟩
  have db : mul d b = g := by
    refine Hom.ext q ?_
    intro j l h _
    obtain ⟨k,c,t⟩ := split_cross (f := u) (g := b.outer) h
    exact (component d b j k l c t h).trans (Classical.choose_spec (each j k c) l t)
  refine ⟨d,mono S hb ?_,db⟩
  rw [assoc,db,e]

/-- The interval chosen by the normalized outer map may be empty.
Every nonempty position has a unique source and target position. -/
theorem factor (f : Hom X Z) :
    ∃ (Y : Shape C) (a : Hom X Y) (b : Hom Y Z),
      Active S a ∧ Inert S b ∧ mul a b = f := by
  let n := f.outer.span
  let a : Arrow X.len n := f.outer.norm
  let b : Arrow n Z.len := Arrow.shift f.outer.first
    (Nat.le_trans (Nat.le_of_eq f.outer.endpoint) f.outer.last_le)
  have ha : Ordinal.Active a := ⟨f.outer.norm_first,f.outer.norm_last⟩
  have hb : Ordinal.Inert b := fun _ _ => rfl
  have eq : a.comp b = f.outer := f.outer.factor
  let u := fun j => Classical.choose (Ordinal.onto ha j)
  let v := fun j => Classical.choose (Ordinal.covers hb j)
  have src (j) : Cross a (u j) j := Classical.choose_spec (Ordinal.onto ha j)
  have tgt (j) : Cross b j (v j) := Classical.choose_spec (Ordinal.covers hb j)
  let core := fun j => f.inner (u j) (v j) (reindex eq (compose_cross (src j) (tgt j)))
  let Y : Shape C := ⟨n,fun j => S.image (core j)⟩
  have uniqueSource (i j) (h : Cross a i j) : u j = i := same_slot (src j) h
  have uniqueTarget (j k) (h : Cross b j k) : v j = k :=
    Fin.ext ((Ordinal.pos hb (tgt j)).trans (Ordinal.pos hb h).symm)
  let A : Hom X Y := {
    outer := a
    inner i j h := (uniqueSource i j h) ▸ S.principal (core j) }
  let B : Hom Y Z := {
    outer := b
    inner j k h := (uniqueTarget j k h) ▸ S.embed (core j) }
  refine ⟨Y,A,B,⟨ha,?_⟩,⟨hb,?_⟩,Hom.ext eq ?_⟩
  · intro i j h
    obtain rfl := uniqueSource i j h
    exact (S.spec (core j)).1
  · intro j k h
    obtain rfl := uniqueTarget j k h
    exact (S.spec (core j)).2.1
  · intro i k h t
    obtain ⟨j,p,q⟩ := split_cross (f := a) (g := b) h
    obtain rfl := uniqueSource i j p
    obtain rfl := uniqueTarget j k q
    exact (component A B _ j _ p q h).trans (S.spec (core j)).2.2

theorem length_le {b : Hom X Y} (h : Inert S b) :
    b.outer.first + X.len ≤ Y.len := by
  rw [← h.1 X.len (Nat.le_refl _)]
  exact b.outer.last_le

def Globe (X : Shape C) : Prop :=
  X.len ≤ 1 ∧ ∀ i, S.globe (X.slot i)

theorem subglobe {b : Hom X Y} (h : Inert S b) (g : Globe S Y) : Globe S X := by
  constructor
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (length_le S h)) g.1
  · intro i
    obtain ⟨j,e⟩ := Ordinal.covers h.1 i
    exact S.subglobe (h.2 _ _ e) (g.2 _)

def sum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum w n + w n

theorem sum_mono (w : Nat → Nat) {i j : Nat} (h : i ≤ j) : sum w i ≤ sum w j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem sum_segment {v w : Nat → Nat} {n a : Nat} (h : ∀ i, i < n → v i ≤ w (a+i)) :
    sum v n + sum w a ≤ sum w (a+n) := by
  induction n with
  | zero => exact Nat.le_of_eq (Nat.zero_add _)
  | succ n ih =>
    have t := ih (fun i e => h i (Nat.lt_succ_of_lt e))
    have u := h n (Nat.lt_succ_self n)
    change sum v n + v n + sum w a ≤ sum w (a+n) + w (a+n)
    omega

theorem sum_strict {v w : Nat → Nat} {n : Nat} (h : ∀ i, i < n → v i ≤ w i)
    (e : sum v n = sum w n) (i : Nat) (hi : i < n) : v i = w i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ i, i < n → v i ≤ w i := fun i k => h i (Nat.lt_succ_of_lt k)
    have p : sum v n ≤ sum w n := by
      have each : ∀ i, i < n → v i ≤ w (0+i) := by simpa using h'
      simpa [sum] using sum_segment each
    have q := h n (Nat.lt_succ_self n)
    rw [sum, sum] at e
    by_cases eq : i = n
    · subst i; omega
    exact ih h' (by omega) (by omega)

def weight (X : Shape C) (i : Nat) : Nat :=
  if h : i < X.len then S.size (X.slot ⟨i,h⟩) else 0

def size (X : Shape C) := X.len + sum (weight S X) X.len

theorem weight_le {b : Hom X Y} (h : Inert S b) (i : Nat) (hi : i < X.len) :
    weight S X i ≤ weight S Y (b.outer.first + i) := by
  obtain ⟨⟨j,hj⟩,e⟩ := Ordinal.covers h.1 ⟨i,hi⟩
  have eq : j = b.outer.first + i := Ordinal.pos h.1 e
  subst j
  simp only [weight,dite_eq_left hi,dite_eq_left hj]
  exact S.le (h.2 _ _ e)

theorem bounds {b : Hom X Y} (h : Inert S b) :
    X.len ≤ Y.len ∧ sum (weight S X) X.len ≤ sum (weight S Y) Y.len := by
  have s := length_le S h
  exact ⟨Nat.le_trans (Nat.le_add_left _ _) s,Nat.le_trans
    (Nat.le_trans (Nat.le_add_right _ _) (sum_segment (weight_le S h))) (sum_mono _ s)⟩

theorem le {b : Hom X Y} (h : Inert S b) : size S X ≤ size S Y :=
  Nat.add_le_add (bounds S h).1 (bounds S h).2

theorem objects_eq {b : Hom X Y} (h : Inert S b) (e : size S X = size S Y) : X = Y := by
  obtain ⟨l,w⟩ := bounds S h
  have t := length_le S h
  unfold size at e
  have same : X.len = Y.len := by omega
  have total : sum (weight S X) X.len = sum (weight S Y) Y.len := by omega
  have start : b.outer.first = 0 := by omega
  cases X with | mk m x =>
  cases Y with | mk n y =>
  change m = n at same
  subst n
  have all : ∀ i, i < m → weight S ⟨m,x⟩ i ≤ weight S ⟨m,y⟩ i := by
    intro i hi
    have h' := weight_le S h i hi
    rw [start,Nat.zero_add] at h'
    exact h'
  have slots : x = y := by
    funext i
    have cmp := sum_strict all total i.val i.isLt
    have wx : weight S ⟨m,x⟩ i.val = S.size (x i) := dite_eq_left i.isLt
    have wy : weight S ⟨m,y⟩ i.val = S.size (y i) := dite_eq_left i.isLt
    rw [wx,wy] at cmp
    obtain ⟨j,p⟩ := Ordinal.covers h.1 i
    have eq : j = i := Fin.ext ((Ordinal.pos h.1 p).trans
      ((congrArg (· + i.val) start).trans (Nat.zero_add i.val)))
    subst j
    exact (S.rigid (h.2 _ _ p) cmp).1
  subst y
  rfl

theorem rigid {b : Hom X Y} (h : Inert S b) (e : size S X = size S Y) :
    X = Y ∧ HEq b (unit X) := by
  obtain rfl := objects_eq S h e
  refine ⟨rfl,heq_of_eq ?_⟩
  have t := length_le S h
  have start : b.outer.first = 0 := by omega
  apply Hom.ext (Arrow.ext fun i hi =>
    (h.1 i hi).trans ((congrArg (· + i) start).trans (Nat.zero_add i)))
  intro i j p q
  obtain rfl := cross_id (i := i) (j := j) q
  exact eq_of_heq (S.rigid (h.2 i i p) rfl).2

end Wreath

noncomputable def wreathSystem {C : Cat} (S : Support C) : Support (wreath C) where
  active := Wreath.Active S
  inert := Wreath.Inert S
  globe := Wreath.Globe S
  size := Wreath.size S
  active_id := Wreath.active_id S
  inert_id := Wreath.inert_id S
  active_mul := Wreath.active_mul S
  inert_mul := Wreath.inert_mul S
  inert_cancel := Wreath.inert_cancel S
  mono := Wreath.mono S
  factor := Wreath.factor S
  lift := Wreath.lift S
  subglobe := Wreath.subglobe S
  le := Wreath.le S
  rigid := Wreath.rigid S

def pointSystem : Support base where
  active _ := True
  inert _ := True
  globe _ := True
  size _ := 0
  active_id _ := trivial
  inert_id _ := trivial
  active_mul _ _ := trivial
  inert_mul _ _ := trivial
  inert_cancel _ _ := trivial
  mono _ := fun _ => rfl
  factor _ := ⟨(),(),(),trivial,trivial,rfl⟩
  lift _ _ := fun _ => ⟨(),rfl,rfl⟩
  subglobe _ _ := trivial
  le _ := Nat.le_refl _
  rigid _ _ := ⟨rfl,HEq.rfl⟩

/-- The active–inert system and globes of the iterated wreath category. -/
noncomputable def thetaSystem : (n : Nat) → Support (theta n)
  | 0 => pointSystem
  | n+1 => wreathSystem (thetaSystem n)

end WeakUnits.Theta.Support
