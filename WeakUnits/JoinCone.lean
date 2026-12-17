module
public import WeakUnits.JoinContraction

@[expose] public section

/-!
# Extension over cones of thin categories
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)
variable {A B C D : Thin} {X K : Space} {V : Part X}

def coneLe (C : Thin) : Option C.Obj → Option C.Obj → Prop
  | _,none => True
  | none,some _ => False
  | some x,some y => C.le x y

/-- Adjoin a new terminal object, represented by none. -/
def cone (C : Thin) : Thin where
  Obj := Option C.Obj
  le := coneLe C
  refl x := by cases x <;> first | exact True.intro | exact C.refl _
  trans := by
    intro x y z p q
    cases x <;> cases y <;> cases z <;> simp only [coneLe] at * <;>
      first | contradiction | exact True.intro | exact C.trans p q

/-- The original full subcategory before adjoining the cone point. -/
def rim (C : Thin) : (cone C).Obj → Prop
  | none => False
  | some _ => True

/-- Nerve inclusion in the cone tested with arbitrary parameter monomorphisms. -/
def Conical (C : Thin) : Prop :=
  ∀ {X K : Space} {V : Part X}, Kan K → ∀ a : Label (rim C) V K,
    ∃ f : Label (total (cone C)) V K, Contains a f

/-- The cone functor. -/
def cn (f : Map A B) : Map (cone A) (cone B) where
  app := Option.map f.app
  mono := by
    intro x y h
    change coneLe A x y at h
    cases x <;> cases y <;> simp only [coneLe] at h <;>
      first | contradiction | exact True.intro | exact f.mono h

theorem cn_mono {f g : Map A B} (p : Below f g) : Below (cn f) (cn g) := by
  intro x
  cases x with
  | none => exact True.intro
  | some a => exact p a

theorem cn_rim (f : Map A A) : Closed (rim A) (cn f) := by
  intro x h
  cases x <;> exact h

theorem cn_preserve (kan : Kan K) (l : Label (rim C) V K) {f g : Map C C}
    (z : Zigzag f g) : Runs l (cn f) ↔ Runs l (cn g) := by
  induction z with
  | up p => exact Runs.step kan l (cn_mono p) (cn_rim _) (cn_rim _)
  | reverse _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

theorem conical_of_contracts (h : Contracts C) : Conical C := by
  intro X K V kan a
  obtain ⟨x,hx⟩ := h
  let k := constant (cone C) (Y := cone C) (some x)
  have lands (p) : rim C (k.app p) := True.intro
  have step : Below k (cn (constant C x)) := by
    intro p
    cases p <;> first | exact True.intro | exact C.refl _
  have h₁ := (Runs.step kan a step (fun p _ => lands p) (cn_rim _)).mp (Runs.land a k lands)
  have h₂ := (cn_preserve kan a hx).mpr h₁
  have e : cn (identity C) = identity (cone C) := map_eq fun t => by cases t <;> rfl
  rw [e] at h₂
  obtain ⟨f,hf⟩ := h₂
  exact ⟨f,fun s x p _ => (hf s x p p).symm⟩

end WeakUnits.Join
