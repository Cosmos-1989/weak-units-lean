module
public import WeakUnits.TreeFunctor
public import WeakUnits.PresentedReflection

@[expose] public section

/-! # Reflection of admissibility by monomorphisms of free cell trees -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace SmallObject.Raw
variable {f : Transform X Y}

theorem map_injective (h : Mono f) :
    Function.Injective (map (J := J) (x := x) (n := n) f) := by
  intro s
  induction s with
  | old t =>
    intro r e
    cases r with
    | old u => exact congrArg old (h _ _ (old.inj e))
    | add => cases e
  | add i a t k ih =>
    intro r e
    cases r with
    | old => cases e
    | add j b u l =>
      change add i (change f a) t k = add j (change f b) u l at e
      obtain ⟨rfl,d,l⟩ := add.inj e
      obtain rfl := eq_of_heq l
      have r : @a = @b := by
        funext y m v
        exact ih v (congrArg (fun z : Input J Y i => z v) (eq_of_heq d))
      rw [r]

theorem reflect_compatible (h : Mono f) {a : Input J X i}
    (k : Compatible (change f a)) : Compatible a where
  v u t := map_injective h ((vert_map _ _ _).trans (k.v u t))
  h g t := map_injective h ((horiz_map _ _ _).trans (k.h g t))

def admissibleBranches : Raw J X x n → Prop
  | .old _ => True
  | .add _ a _ _ => (∀ {y m} t, Good (@a y m t)) ∧ Compatible a

theorem Good.branches {s : Raw J X x n} (g : Good s) : admissibleBranches s := by
  cases g with
  | old => trivial
  | add l b _ _ => exact ⟨l,b⟩

theorem reflect_good (h : Mono f) {s : Raw J X x n} (k : Good (map f s)) : Good s := by
  induction s with
  | old t => exact .old t
  | add i a t g ih =>
    change Good (add i (change f a) t g) at k
    exact .add (fun u => ih u (k.branches.1 u)) (reflect_compatible h k.branches.2) t g

end SmallObject.Raw

theorem SmallObject.map_mono (J : I → Test C) {f : Transform X Y} (h : Mono f) :
    Mono (SmallObject.map J f) :=
  fun _ _ _ _ e => Subtype.ext (Raw.map_injective h (congrArg Subtype.val e))

end
end WeakUnits.Theta
