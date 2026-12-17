module
public import WeakUnits.JoinSlots

@[expose] public section

/-! # Finiteness of iterated slot decompositions -/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.Relative.Terminal
variable {X Y : Type} {B : Thin}

def Listed (X : Type) := ∃ s : List X, ∀ x, x ∈ s

theorem Listed.embed (h : Listed Y) (f : X → Y) (inj : ∀ a b, f a = f b → a = b) :
    Listed X := by
  classical
  obtain ⟨s,t⟩ := h
  let g (y : Y) := if p : ∃ x, f x = y then some p.choose else none
  refine ⟨s.filterMap g,fun x => List.mem_filterMap.mpr ⟨f x,t _,?_⟩⟩
  have e : ∃ z, f z = f x := ⟨x,rfl⟩
  simp only [g,dite_eq_left e,inj _ _ e.choose_spec]

theorem Listed.bits (h : Listed X) : Listed (X → Bool) := by
  classical
  obtain ⟨s,t⟩ := h
  suffices ∃ l : List (X → Bool), ∀ f : X → Bool, ∃ g ∈ l, ∀ x ∈ s, g x = f x by
    obtain ⟨l,a⟩ := this
    refine ⟨l,fun f => ?_⟩
    obtain ⟨g,b,c⟩ := a f
    exact (show g = f from funext fun x => c x (t x)) ▸ b
  clear t
  induction s with
  | nil => exact ⟨[fun _ => false],fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
  | cons x l ih =>
    obtain ⟨u,h⟩ := ih
    let g (f : X → Bool) (b : Bool) (y : X) := if y = x then b else f y
    refine ⟨u.flatMap (fun f => [g f true,g f false]),fun f => ?_⟩
    obtain ⟨p,a,b⟩ := h f
    refine ⟨g p (f x),List.mem_flatMap.mpr ⟨p,a,by cases f x <;> simp⟩,?_⟩
    intro y e
    by_cases d : y = x
    · simp [g,d]
    · exact (ite_eq_right d).trans (b y ((List.mem_cons.mp e).resolve_left d))

theorem Listed.subsets (h : Listed X) : Listed (X → Prop) := by
  classical
  apply h.bits.embed (fun p x => decide (p x))
  intro p q e
  funext x
  exact propext (by simpa using congrFun e x)

theorem horizontal_finite (n : Nat) : FiniteOrder (horizontal n) := by
  have h : Listed (Fin (n+1)) := ⟨_,List.mem_finRange⟩
  exact ⟨fun p q a b => Subtype.ext (funext fun x => propext ⟨a x,b x⟩),
    h.subsets.embed (fun p => p.val) (fun _ _ => Subtype.ext)⟩

variable {E : Type} {R : E → E → Prop}

theorem Slots.horizontal_case (n : Nat) (T : Slots E (horizontal n)) (R : E → E → Prop) :
    Conical (T.diagram R).groth :=
  (T.diagram R).conical (horizontal_finite n) (.inr (horizontal_contract n))

theorem Listed.prod (h : Listed X) (k : Listed Y) : Listed (X × Y) := by
  obtain ⟨s,t⟩ := h
  obtain ⟨u,v⟩ := k
  exact ⟨s.flatMap (fun x => u.map (Prod.mk x)), fun ⟨x,y⟩ =>
    List.mem_flatMap.mpr ⟨x,t x,List.mem_map.mpr ⟨y,v y,rfl⟩⟩⟩

open Diagram.Pt
theorem Diagram.finite {A : Thin} (D : Diagram A B) (a : FiniteOrder A)
    (b : FiniteOrder B) (h : ∀ x, FiniteOrder (D.F x)) : FiniteOrder D.groth := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ u v
    apply Subtype.ext
    cases x <;> cases y <;> first | exact False.elim hx | exact False.elim hy | skip
    · exact congrArg (root (D := D)) (a.antisymm _ _ u v)
    · exact False.elim v
    · exact False.elim u
    · rename_i i p j q
      obtain ⟨e,r⟩ := u
      obtain ⟨d,s⟩ := v
      have w := b.antisymm i j e d
      subst j
      rw [D.unit] at r s
      exact congrArg (slot (D := D) i) ((h i).antisymm p q r s)
  · obtain ⟨s,t⟩ := a.finite
    obtain ⟨u,v⟩ := b.finite
    let f (p : A.Obj) : D.groth.Obj := ⟨root p,True.intro⟩
    let g (i : B.Obj) (p : (D.F i).Obj) : D.groth.Obj := ⟨slot i p,True.intro⟩
    refine ⟨s.map f ++ u.flatMap (fun i => (h i).finite.choose.map (g i)),?_⟩
    rintro ⟨x,hx⟩
    cases x with
    | root p => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,t p,rfl⟩))
    | slot i p => exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨i,v i,List.mem_map.mpr ⟨p,(h i).finite.choose_spec p,rfl⟩⟩))
    | cap => exact False.elim hx

theorem Slots.finite (T : Slots E B) (R : E → E → Prop) (e : Listed E)
    (b : FiniteOrder B) (j : ∀ i, Listed (T.J i)) : FiniteOrder (T.diagram R).groth := by
  apply Diagram.finite _ _ b
  · intro i
    refine ⟨fun p q a d => funext fun k => Levels.ext fun x => ⟨a k x,d k x⟩,?_⟩
    apply ((j i).prod e.bits).subsets.embed (fun p x => (p x.1).has x.2)
    exact fun _ _ h => funext fun k => Levels.ext fun x => Iff.of_eq (congrFun h (k,x))
  · refine ⟨fun p q a d => face_eq fun x => ⟨a x,d x⟩,?_⟩
    have sub : Listed (Subdivision.ideals R).Obj :=
      e.bits.embed (fun p => p.val) (fun _ _ => Subtype.ext)
    exact sub.subsets.embed (fun p => p.has) (fun _ _ h => face_eq fun x => Iff.of_eq (congrFun h x))

theorem Slots.iterated_horizontal {E' : Type} {n : Nat} (T : Slots E (horizontal n))
    (e : Listed E) (j : ∀ i, Listed (T.J i)) (U : Slots E' (T.diagram R).groth)
    (R' : E' → E' → Prop) : Conical (U.diagram R').groth :=
  T.flattened_case R U R' (horizontal_finite n) (T.finite R e (horizontal_finite n) j)
    (.inr (horizontal_contract n))

end WeakUnits.Join
