module
public import WeakUnits.SiteAttachment

@[expose] public section

/-!
# Lexicographic attachment

Three successive sequential unions implement the ordinal order of
the triple of generator counts. Lower coordinates need not be bounded
by any function of the higher ones.
-/
namespace WeakUnits.Theta.Site
variable {C : Cat} {X K L : SetPre C} {B : Part X} {T : Pre C}

/-- Sequential gluing of lifts. A section can first appear at any stage,
and all choices of stage yield the same value. -/
theorem lift_union {p : NatMap K L} (F : Nat → Part X) (step : ∀ n, Below (F n) (F (n+1)))
    (sub : ∀ n, Below (F n) B)
    (exhaust : ∀ {m} (x : X.obj m), B.has x → ∃ n, (F n).has x)
    (lift : ∀ n, Lifts p (step n)) : Lifts p (sub 0) := by
  intro a b h
  let Stage (n : Nat) := {s : Label (F n) K // s.post p = b.restr (sub n)}
  have extend (n : Nat) (s : Stage n) :
      ∃ t : Stage (n+1), t.val.restr (step n) = s.val := by
    obtain ⟨t,ht,hb⟩ := lift n s.val (b.restr (sub (n+1))) s.property
    exact ⟨⟨t,hb⟩,ht⟩
  let tower : ∀ n, Stage n := Nat.rec (motive := Stage)
    ⟨a,h⟩ (fun n s => Classical.choose (extend n s))
  have succ (n : Nat) : (tower (n+1)).val.restr (step n) = (tower n).val :=
    Classical.choose_spec (extend n (tower n))
  have inc {i j : Nat} (e : i ≤ j) : Below (F i) (F j) := by
    induction e with
    | refl => exact fun _ h => h
    | step _ ih => exact ih.trans (step _)
  have compat {i j : Nat} (e : i ≤ j) : (tower j).val.restr (inc e) = (tower i).val := by
    induction e with
    | refl => rfl
    | step h' ih =>
      exact (congrArg (fun z => Label.restr z (inc h')) (succ _)).trans ih
  let val {m} (x : X.obj m) (hx : B.has x) :=
    (tower (Classical.choose (exhaust x hx))).val.val x (Classical.choose_spec (exhaust x hx))
  have val_stage {m} (x : X.obj m) (hx : B.has x) (n) (hn : (F n).has x) :
      val x hx = (tower n).val.val x hn := by
    let j := Classical.choose (exhaust x hx)
    have hj : (F j).has x := Classical.choose_spec (exhaust x hx)
    rcases Nat.le_total j n with e|e
    · exact (Label.at_eq (compat e) x hj).symm
    · exact Label.at_eq (compat e) x hn
  have nat {k m} (f : C.hom k m) (x : X.obj m) (hx : B.has x) :
      val (X.res f x) (B.stable f hx) = K.res f (val x hx) := by
    obtain ⟨n,hn⟩ := exhaust x hx
    exact (val_stage _ (B.stable f hx) n ((F n).stable f hn)).trans
      (((tower n).val.natural f x hn).trans (congrArg (K.res f) (val_stage x hx n hn).symm))
  refine ⟨⟨val,nat⟩, Label.ext (fun x hx => val_stage x (sub 0 x hx) 0 hx), ?_⟩
  apply Label.ext
  intro m x hx
  obtain ⟨n,hn⟩ := exhaust x hx
  exact (congrArg (fun z => p.app z) (val_stage x hx n hn)).trans
    (Label.at_eq (tower n).property x hn)

theorem Exact.union (F : Nat → Part X) (sub : ∀ n, Below (F n) B)
    (exhaust : ∀ {m} (x : X.obj m), B.has x → ∃ n, (F n).has x)
    (step : ∀ n, Exact T (F n) (F (n+1))) : Exact T (F 0) B :=
  ⟨sub 0,fun u => lift_union F (fun n => (step n).choose) sub exhaust
    (fun n => (step n).choose_spec u)⟩

structure Weight where
  top : Nat
  middle : Nat
  bottom : Nat

namespace Weight
def lt (w v : Weight) : Prop :=
  w.top < v.top ∨ (w.top = v.top ∧ w.middle < v.middle) ∨
    (w.top = v.top ∧ w.middle = v.middle ∧ w.bottom < v.bottom)

def succ (w : Weight) : Weight := ⟨w.top,w.middle,w.bottom+1⟩

theorem trans {u v w : Weight} (a : u.lt v) (b : v.lt w) : u.lt w := by
  unfold lt at *
  omega

theorem before_succ {u v : Weight} : u.lt v.succ ↔ u.lt v ∨ u = v := by
  cases u
  cases v
  simp only [lt,succ,Weight.mk.injEq]
  omega

theorem irreflexive {u : Weight} : ¬ u.lt u := by
  unfold lt
  omega

end Weight

/-- Restrictions of a new section either stay over the same principal
arrow, go into the original part or strictly lower the weight. -/
structure Grading (A : Part X) (R : Type) where
  arrow : ∀ {x}, X.obj x → R
  wt : R → Weight
  lower : ∀ {x y} (f : C.hom x y) (s : X.obj y), ¬ A.has s → ¬ A.has (X.res f s) →
    arrow (X.res f s) = arrow s ∨ (wt (arrow (X.res f s))).lt (wt (arrow s))

namespace Grading
variable {A : Part X} {R : Type} (G : Grading A R)

def before (v : Weight) : Part X where
  has s := A.has s ∨ (G.wt (G.arrow s)).lt v
  stable := by
    intro x y f s h
    by_cases e : A.has s
    · exact .inl (A.stable f e)
    by_cases p : A.has (X.res f s)
    · exact .inl p
    right
    rcases G.lower f s e p with t | t
    · rw [t]
      exact h.resolve_left e
    exact Weight.trans t (h.resolve_left e)

theorem start : G.before ⟨0,0,0⟩ = A := by
  apply Part.ext
  intro x s
  change A.has s ∨ (G.wt (G.arrow s)).lt ⟨0,0,0⟩ ↔ _
  simp [Weight.lt]

theorem included {u v : Weight} (h : u.lt v) : Below (G.before u) (G.before v) :=
  fun _ a => a.imp_right (fun l => Weight.trans l h)

theorem exhaust (step : ∀ w, Exact T (G.before w) (G.before w.succ)) :
    Exact T A (full X) := by
  have low (i j) : Exact T (G.before ⟨i,j,0⟩) (G.before ⟨i,j+1,0⟩) := by
    refine Exact.union (fun k => G.before ⟨i,j,k⟩)
      (fun k => G.included (u := ⟨i,j,k⟩) (v := ⟨i,j+1,0⟩) (.inr (.inl ⟨rfl,Nat.lt_succ_self _⟩))) ?_
      (fun k => step ⟨i,j,k⟩)
    intro x s h
    refine ⟨(G.wt (G.arrow s)).bottom+1,?_⟩
    rcases h with h|h
    · exact .inl h
    right
    simp only [Weight.lt] at h ⊢
    omega
  have mid (i) : Exact T (G.before ⟨i,0,0⟩) (G.before ⟨i+1,0,0⟩) := by
    refine Exact.union (fun j => G.before ⟨i,j,0⟩)
      (fun _ => G.included (.inl (Nat.lt_succ_self _))) ?_ (low i)
    intro x s h
    refine ⟨(G.wt (G.arrow s)).middle+1,?_⟩
    rcases h with h|h
    · exact .inl h
    right
    simp only [Weight.lt] at h ⊢
    omega
  have result : Exact T (G.before ⟨0,0,0⟩) (full X) :=
    Exact.union (fun i => G.before ⟨i,0,0⟩) (fun _ => top _) (fun s _ =>
      ⟨(G.wt (G.arrow s)).top+1,.inr (.inl (Nat.lt_succ_self _))⟩) mid
  rw [G.start] at result
  exact result

end Grading
end WeakUnits.Theta.Site
