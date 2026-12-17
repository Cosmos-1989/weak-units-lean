module
public import WeakUnits.Regions
public import WeakUnits.FamilyMaps

@[expose] public section

/-! # Composition and substitution of regions -/
namespace WeakUnits.Cutting.Book
open Words
variable {G C J I : Type} {M : Model G C} {K : Book M} {a d : C}
    {b : J → C} {c : I → C} {P Q : J → Prop} {m n : (J → C) → C}

theorem idle (h : K.top.count a = 0) : K.top.seq a a a := by
  obtain ⟨u,_⟩ := K.empty a
  have t := weight _ u.seq
  have r := u.seq
  rw [K.ends.left r (by omega),K.ends.right u.seq (by omega)] at r
  exact r

namespace Regions

def none (b : J → C) (h : K.top.count a = 0) :
    K.Regions a b (fun _ => False) (fun _ => a) where
  name _ e := False.elim e
  full x := False.elim (K.no_events h x)
  mono _ e := False.elim e
  seq _ := idle h
  mark _ _ e := False.elim e

def one (K : Book M) (b : J → C) (j : J) :
    K.Regions (b j) b (fun i => i = j) (fun v => v j) where
  name i e := by cases e; exact id
  full x := ⟨j,rfl,x,rfl⟩
  mono i e := by cases e; exact fun _ _ => id
  seq u := (u j).seq
  mark t i e := by cases e; exact fun _ => rfl

variable (U : K.Regions a b P m)

noncomputable def add (V : K.Regions d b Q n) {mul : C → C → C}
    (pair : K.Pairing mul a d) (dis : ∀ i, P i → Q i → False) :
    K.Regions (mul a d) b (fun i => P i ∨ Q i) (fun v => mul (m v) (n v)) := by
  classical
  let f := fun i (e : P i ∨ Q i) (x : K.E (b i)) => if h : P i then
    pair.name (.inl (U.name i h x)) else pair.name (.inr (V.name i (e.resolve_left h) x))
  refine ⟨f,?_,?_,fun v => pair.seq (U.join v) (V.join v),?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := pair.all y
    cases x with
    | inl x =>
      obtain ⟨i,h,t,rfl⟩ := U.full x
      exact ⟨i,.inl h,t,by simp [f,h]⟩
    | inr x =>
      obtain ⟨i,h,t,rfl⟩ := V.full x
      have k : ¬ P i := fun e => dis i e h
      exact ⟨i,.inr h,t,by simp [f,k]⟩
  · intro i e x y r
    by_cases h : P i
    · simp only [f,dite_eq_left h,pair.order]
      exact U.mono _ _ _ _ r
    simp only [f,dite_eq_right h,pair.order]
    exact V.mono _ _ _ _ r
  intro t i e x
  by_cases h : P i
  · simp only [f,dite_eq_left h]
    exact (pair.mark (U.join t) (V.join t) (.inl (U.name i h x))).trans (U.mark t i h x)
  have k := e.resolve_left h
  simp only [f,dite_eq_right h]
  exact (pair.mark (U.join t) (V.join t) (.inr (V.name i k x))).trans (V.mark t i k x)

def layout (U : K.Regions a b (fun _ => True) m) : Layout M (K.R a) J U.occ where
  arrow := b
  slot i := ⟨_,K.eq _,K.D _,U.frame i trivial⟩

variable (V : K.Regions a b (fun _ => True) m) (parent : I → J)
    {g : J → (I → C) → C}
    (W : ∀ j, K.Regions (b j) c (fun i => parent i = j) (g j))

def subst (V : K.Regions a b (fun _ => True) m) (parent : I → J)
    (W : ∀ j, K.Regions (b j) c (fun i => parent i = j) (g j)) :
    K.Regions a c (fun _ => True) (fun v => m (fun j => g j v)) where
  name i _ x := V.name (parent i) trivial ((W (parent i)).name i rfl x)
  full := by
    intro x
    obtain ⟨j,_,y,rfl⟩ := V.full x
    obtain ⟨i,e,z,t⟩ := (W j).full y
    change parent i = j at e
    subst j
    exact ⟨i,trivial,z,congrArg (V.name (parent i) trivial) t⟩
  mono i _ x y r := V.mono _ _ _ _ ((W (parent i)).mono i rfl x y r)
  seq t := V.seq (fun j => (W j).join t)
  mark t i _ x := (V.mark (fun j => (W j).join t) (parent i) trivial _).trans
    ((W (parent i)).mark t i rfl x)

theorem congr (V : K.Regions a b P n)
    (h : ∀ t : K.Samples b, m (first t) = n (first t) ∧ m (last t) = n (last t))
    (i) (e : P i) : U.name i e = V.name i e := by
  funext x
  apply K.detect
  intro v
  obtain ⟨t,rfl⟩ := U.onto v
  have eq : U.join t = V.join t := Pair.ext (h t).1 (h t).2
  exact (U.mark t i e x).trans (((V.mark t i e x).symm).trans
    (congrArg (fun p => p.mark (V.name i e x)) eq.symm))

include W in
theorem inclusion {r} (Z : K.Regions a c (fun _ => True) r)
    (h : ∀ t : K.Samples c, (V.subst parent W).join t = Z.join t)
    (i : I) (x) : Z.occ i x → V.occ (parent i) x := by
  rintro ⟨_,u,rfl⟩
  refine ⟨trivial,_,congrFun ((V.subst parent W).congr Z
    (fun t => ⟨congrArg Pair.left (h t),congrArg Pair.right (h t)⟩) i trivial) u⟩

end Regions
end WeakUnits.Cutting.Book
