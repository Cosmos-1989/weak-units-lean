module
public import WeakUnits.NaturalFillers

@[expose] public section

/-! # A target test using only objectwise simplicial homotopy equivalences -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub HEquiv)
open Pasting.Fillers
variable {J : Category.{0,0}} {C : Cat} {T : Target J C}

/-- Every embedding of this particular diagram that is a homotopy
equivalence at each evaluation has a natural retraction. -/
def Retractable (T : Target J C) : Prop :=
  ∀ {S : Target J C} (i : Change T S),
    (∀ a x n, Function.Injective (@((i.val a).val x).app n)) →
    (∀ a x, HEquiv ((i.val a).val x)) →
    ∃ r : Change S T, ∀ a x n (s : ((T.obj a).obj x).obj n),
      ((r.val a).val x).app (((i.val a).val x).app s) = s

theorem retractable (h : Injective T) : Retractable T := by
  intro S i l g
  exact h i l (fun a x => (g a x).vertical (l a x))
    ⟨fun _ => ⟨fun _ => Pasting.identity _,fun _ _ => rfl⟩,fun _ _ => rfl⟩

/-- The single embedding used to descend the end calculation is the
coaugmentation to the incoming-arrow resolution. -/
theorem split_of_retractable (h : Retractable T) : Nonempty T.Splitting := by
  obtain ⟨g,e⟩ := h T.unit (fun a x => Incoming.mono (T.row x) a)
    (fun a x => Incoming.weak (T.row x) a)
  exact ⟨⟨g,fun s => e _ _ _ s⟩⟩

end WeakUnits.Theta.Indexed
