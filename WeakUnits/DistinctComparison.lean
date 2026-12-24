module
public import WeakUnits.NamedSource

@[expose] public section

/-! # Reduction of relative comparison to words whose occurrences have pairwise distinct names -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

namespace Address
variable {l m n r s : Forest} {α : Name}

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Native.Diagram Native.FreeSource
open Band Panel
variable {p q : Alphabet.Word (two G)} (D : Widths U)

open PureSite.Term (closed_inverse pulledMap)
variable {A : Alphabet.Word (two G) → Prop} (d : PureSite.Term.Closed A)
    (j : ∀ ⦃x⦄, (letters₂ G).generated x → A x)
    {Y : Pre (siteCat 2)} (e : Fin 2 → (space (PureSite.Term.sections d) Y).obj 0)
    (w : (Panel.Family d j).New)

def Required (u : (family d j).New) : Prop :=
  Seamless (readDisk u.val) ∧ 2 ≤ number D (readDisk u.val) ∧ Distinct (readDisk u.val) ∧
  (decorate D G).Visible (readDisk u.val)

theorem required (h : Seamless (readDisk w.val)) (v : 2 ≤ number D (readDisk w.val)) :
    Required D d j (lift D d j w) :=
  ⟨(erase G).seamless (by rw [show (lift D d j w).val = name D w.val from rfl,read_name,forget]; exact h),
    (same_branches D w.val).symm ▸ v,separated D _,visible D _⟩

theorem relative (k : Target 2 Y)
    (t : ∀ u : (family d j).New, Required D d j u →
      (family d j).ExistsAt (source d j e).maps u) : (Panel.Family d j).Relative e := by
  apply (Panel.Family d j).induction e k.fibrant.injective
  intro v
  by_cases h : Seamless (readDisk v.val)
  · rcases Nat.lt_or_ge (number D (readDisk v.val)) 2 with r|r
    · intro g m L W
      exact ((Panel.Family d j).stage v).path_contraction _ _ m k.fibrant
        (Classical.choice (small D v.property.2 (Nat.le_of_lt_succ r))) W
    exact descend D d j e v h ((family d j).from_existence (source d j e).maps k
      ((letters₂ (Tagged G)).connected _ (includes j) (lift D d j v))
      (t _ (required D d j v h r)))
  exact automatic d j e D k.fibrant v h

theorem via_named (M : PureSite.Term.Source.Scale Y) (h : Seamless (readDisk w.val))
    (F : (source d j e).Substitution (lift D d j w)) (p : F.Padding)
    (a : M.smaller (M.weight ((letters₂ G).problem d j e) w) (source d j e) (lift D d j w))
    (b : M.smaller (M.weight ((letters₂ G).problem d j e) w) F.target F.word) :
    M.Rule ((letters₂ G).problem d j e) w := by
  rw [← original D d j e w]
  apply PureSite.Term.Source.Scale.Rule.separated (over D d j e w) (names D d j e w h)
    ((letters₂ (Tagged G)).connected _ (includes j) _) F p
  · rw [original]; exact a
  rw [original]; exact b

end Address

end Wiring

end
end WeakUnits.Cells.Plane
