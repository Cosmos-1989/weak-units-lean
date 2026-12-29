module
public import WeakUnits.ActualPositiveMaps

@[expose] public section

/-! # Deleting the formal point preserves parameter spaces from any empty-ended subobject -/

namespace WeakUnits.Theta.Positive.Concrete
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
variable {C : Cat} {W : Wide C} {X : SetPre (Augmented.cat W)} {A B : Part X}
    {R S : Pre (Augmented.cat W)} {K L : Simp}

def omitPoint (h : NoExtra A) (R : Pre (Augmented.cat W)) :
    Map (Site.space A R) (complex A (Augmented.forget R)) where
  app s := {
    val := fun {x} => match x with
      | none => fun t k => (h t k).elim
      | some _ => fun t k => s.val t k
    natural := by
      rintro (_|x) (_|y) f t k
      · exact (h t k).elim
      · cases f
      · exact (h t k).elim
      exact s.natural (x := some x) (y := some y) f t k }
  natural := by
    intro m n u s
    apply Site.Label.ext
    rintro (_|x) t k
    · exact (h t k).elim
    rfl

def discard (h : NoExtra A) (R : Pre (Augmented.cat W)) :
    SimpIso (Site.space A R) (complex A (Augmented.forget R)) where
  to := omitPoint h R
  inv := applyMap A (Augmented.out ⟨fun _ => Pasting.identity _,fun _ _ _ => rfl⟩)
  left := by
    intro m s
    apply Site.Label.ext
    rintro (_|x) t k
    · exact (h t k).elim
    rfl
  right := by
    intro m s
    apply Site.Label.ext
    rintro (_|x) t k
    · exact (h t k).elim
    rfl

theorem discard_select (h : NoExtra A) (k : NoExtra B) (i : Below A B) :
    (select R i).thenMap (discard h R).to =
      (discard k R).to.thenMap (select (Augmented.presheaf (Augmented.forget R)) i) := by
  apply Map.ext
  intro m s
  apply Site.Label.ext
  rintro (_|x) t p
  · exact (h t p).elim
  rfl

end
end WeakUnits.Theta.Positive.Concrete
