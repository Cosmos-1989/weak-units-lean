module
public import WeakUnits.SmallComparison

@[expose] public section

/-! # The remaining degree-two comparison steps for a common four-dimensional target -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1}

open Native.Diagram Theta.Positive.PureSite Native.FreeSource
variable {p q : Alphabet.Word (two G)}

variable {D : Alphabet.Word (two G) → Prop} (d : PureSite.Term.Closed D)
    (i : ∀ ⦃x⦄, (letters₂ G).generated x → D x)
    {Y : Pre (siteCat 2)} (e : Fin 2 → (space (PureSite.Term.sections d) Y).obj 0)

theorem simple_rule (B : Widths U) (M : PureSite.Term.Source.Scale Y)
    (w : (Family d i).New)
    (h : Seamless (readDisk w.val) → number B (readDisk w.val) ≤ 1) :
    M.Rule ((letters₂ G).problem d i e) w := by
  have c : Nonempty (Bar.Contracts (PureSite.Term.presentations w.val)) := by
    by_cases q : Seamless (readDisk w.val)
    · exact small B w.property.2 (h q)
    apply Classical.byContradiction
    intro r
    exact q (fun _ _ k => r (Picture.contracts B k))
  exact .simple (Classical.choice c)

open Theta.Positive.Rect
section
variable {E : (objects O).Ends → Type} {L : (PathCode.paths E).Ends → Type}
    {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (u : Presents T R) (k : Outer.CompleteSegal T) (v : Multi.Top T)
include u k v

theorem free_small
    (f : Fin 2 → (space (PureSite.Term.sections (closed_few (PathCode.widths E) L))
      (Presents.lower₂ R)).obj 0) :
    (smallFamily (PathCode.widths E) L).Relative f :=
  relative_few _ (u.degree₂ k v).fibrant f

theorem free_remaining {A : Alphabet.Word (two L) → Prop} (d : PureSite.Term.Closed A)
    (j : ∀ ⦃x⦄, (letters₂ L).generated x → A x)
    (f : Fin 2 → (space (PureSite.Term.sections d) (Presents.lower₂ R)).obj 0)
    (r : ∀ w : (Family d j).New, Seamless (readDisk w.val) →
      2 ≤ number (PathCode.widths E) (readDisk w.val) → (Family d j).ExistsAt f w) :
    (Family d j).Relative f :=
  remaining _ d j f (u.degree₂ k v) r

end

end Panel

end
end WeakUnits.Cells.Plane
