module
public import WeakUnits.WeightedSections

@[expose] public section

/-! # An objectwise contraction of the relative simplicial replacement -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

def center (D : Part P) (x : C.Obj) : Map (P.const.obj x) ((resolution D).obj x) :=
  ⟨fun s => ⟨s,fun h => Bar.String.const (first h) _⟩,fun _ _ => rfl⟩

def expand (s : Entry D x n) (t : Arrow n 1) : Entry D x n :=
  ⟨s.label,fun h => (initial h).switch (s.trace h) t⟩

theorem Entry.same {s t : Entry D x n} (e : s.label = t.label)
    (r : ∀ h k, HEq (s.trace h) (t.trace k)) : s = t := by
  cases s
  cases t
  cases e
  exact congrArg (Entry.mk _) (funext fun h => eq_of_heq (r h h))

def shrink (D : Part P) (x : C.Obj) :
    Pasting.Homotopy (((project D).val x).thenMap (center D x)) (Pasting.identity _) where
  run := expand
  natural u s t := Entry.same rfl (fun h _ => heq_of_eq ((initial h).res (s.trace h) t u))
  start s := Entry.same rfl (fun h _ => heq_of_eq ((initial h).start (s.trace h)))
  finish s := Entry.same rfl (fun h _ => heq_of_eq ((initial h).finish (s.trace h)))

theorem project_equiv (D : Part P) (x : C.Obj) : HEquiv ((project D).val x) :=
  ⟨center D x,.step (shrink D x),.refl _⟩

theorem into_equiv (D : Part P) (k : InjectiveFibrant T) :
    HEquiv ((project D).into T) :=
  Positive.Entire.into_equiv (project_equiv D) k

def previous (i : Below B D) : Transform B.asPre.const (resolution D) where
  val _ := ⟨fun s => ⟨s.val,fun h => (h (i _ s.property)).elim⟩,fun _ s =>
    Entry.old_ext rfl (i _ s.property)⟩
  natural f s := Entry.old_ext rfl (i _ (B.stable f s.property))

theorem previous_mono (i : Below B D) : SmallObject.Mono (previous i) :=
  fun _ _ _ _ e => Subtype.ext (congrArg Entry.label e)

end WeakUnits.Theta.Attachment
