module
public import WeakUnits.Weight
public import WeakUnits.PresentationDescent

@[expose] public section

/-!
# The pasting argument over all principal arrows

We enlarge the domain of an individual attachment by the entire preceding
stage. This does not require that its proper faces be distinct in the
ambient presheaf. The complement, including all its degeneracies, is
separated from the complements belonging to other arrows of that weight.
-/
namespace WeakUnits.Theta.Site.Grading
open CutMaps (Thin)

variable {C : Cat} {X : SetPre C} {A : Part X} {R : Type} (G : Grading A R)

/-- All earlier arrows together with the single arrow r. -/
def piece (r : R) : Part X where
  has s := (G.before (G.wt r)).has s ∨ G.arrow s = r
  stable := by
    intro x y f s h
    rcases h with l|rfl
    · exact .inl ((G.before _).stable f l)
    by_cases old : A.has s
    · exact .inl (.inl (A.stable f old))
    by_cases out : A.has (X.res f s)
    · exact .inl (.inl out)
    exact (G.lower f s old out).elim Or.inr (fun l => .inl (.inr l))

def single (r : R) : SetPre C where
  obj x := {s : X.obj x // (G.piece r).has s}
  res f s := ⟨X.res f s.val,(G.piece r).stable f s.property⟩
  ident _ := Subtype.ext (X.ident _)
  comp f g _ := Subtype.ext (X.comp f g _)

def old (r : R) : Part (G.single r) where
  has s := (G.before (G.wt r)).has s.val
  stable f _ h := (G.before _).stable f h

def forget (r : R) : NatMap (G.single r) X :=
  ⟨fun s => s.val,fun _ _ => rfl⟩

theorem arrow_eq (r : R) {x} (t : (G.single r).obj x) (h : ¬ (G.old r).has t) :
    G.arrow t.val = r := t.property.resolve_left h

def cells (w : Weight) : Attachment (G.before w) (G.before w.succ)
    (fun r : {a // G.wt a = w} => G.single r.val) (fun r => G.old r.val) where
  atCell r := G.forget r.val
  old := fun _ h => h.imp_right (fun l => Weight.before_succ.mpr (.inl l))
  land := by
    rintro x ⟨r,rfl⟩ s
    rcases s.property with h|h
    · exact h.imp_right (fun l => Weight.before_succ.mpr (.inl l))
    exact .inr (Weight.before_succ.mpr (.inr (congrArg G.wt h)))
  boundary := by
    rintro x ⟨r,rfl⟩ s
    exact Iff.rfl
  cover := by
    intro x s hs h
    have same : G.wt (G.arrow s) = w :=
      (Weight.before_succ.mp (hs.resolve_left fun e => h (.inl e))).resolve_left
        (fun l => h (.inr l))
    exact ⟨⟨G.arrow s,same⟩,⟨s,.inr rfl⟩,rfl⟩
  separate := by
    intro x i j s t hs ht e
    have eq : i = j := Subtype.ext ((G.arrow_eq i.val s hs).symm.trans
      ((congrArg G.arrow e).trans (G.arrow_eq j.val t ht)))
    subst j
    have a : s = t := Subtype.ext e
    subst t
    rfl

/-- The data still needed from the geometry of each arrow. No lifting
hypothesis on its boundary or on the successive stages appears here. -/
def Presented (S : Support C) : Prop :=
  ∀ r, ∃ I : Thin, Nonempty (Presentation S (G.old r) I) ∧ Join.Conical I

theorem pasting {T : Pre C} {S : Support C} (H : Collapse C S) (P : G.Presented S)
    (fib : Descent.Injective T) (cyl : Cylinders T) (seg : S.Segal T) :
    Exact T A (full X) := by
  apply G.exhaust
  intro w
  apply (G.cells w).exact
  intro r
  obtain ⟨I,⟨D⟩,c⟩ := P r.val
  exact D.exact H c fib cyl seg

/-- For actual Θₙ the collapse hypotheses are theorems. -/
theorem theta_pasting {n : Nat} {X : SetPre (theta n)} {A : Part X}
    (G : Grading A R) {T : Pre (theta n)} (P : G.Presented (Support.thetaSystem n))
    (fib : Descent.Injective T) (cyl : Cylinders T) (seg : (Support.thetaSystem n).Segal T) :
    Exact T A (full X) :=
  G.pasting (Collapse.thetaClosed n) P fib cyl seg

end WeakUnits.Theta.Site.Grading
