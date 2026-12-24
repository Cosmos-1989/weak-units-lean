module
public import WeakUnits.InverseFamilies

@[expose] public section

/-! # Separating all occurrences in a comparison source with prescribed endpoints -/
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

theorem erased_letter {x : Alphabet.Word (two (Tagged G))}
    (h : (letters₂ (Tagged G)).generated x) : (letters₂ G).generated ((erase G).word x) := by
  rw [area_generated,(erase G).disk,area_erase]
  exact area_generated.mp h

include j in
theorem includes :
    ∀ ⦃x⦄, (letters₂ (Tagged G)).generated x → PureSite.Term.inverse (erase G).nerve A x :=
  fun _ h => j (erased_letter h)

abbrev family := Panel.Family (closed_inverse (erase G).nerve d) (includes j)

abbrev source :=
  (letters₂ (Tagged G)).problem (closed_inverse (erase G).nerve d) (includes j)
    (fun i => pulledMap (erase G).nerve d (e i))

def lift : (family d j).New :=
  ⟨name D w.val,(congrArg A (forget_name D w.val).symm).mp w.property.1,
    fun h => w.property.2 ((generator_iff D _).mp h)⟩

def over : (source d j e).Substitution (lift D d j w) where
  target := (letters₂ G).problem d j e
  map := (erase G).nerve
  hit := by
    change A ((erase G).word (name D w.val)) ∧ ¬ (letters₂ G).generated ((erase G).word (name D w.val))
    rw [forget_name]
    exact w.property

theorem original : (over D d j e w).word = w := Subtype.ext (forget_name D w.val)

theorem names (h : Seamless (readDisk w.val)) : (over D d j e w).Names := by
  refine ⟨naming D h,?_⟩
  funext i
  apply Site.Label.ext
  intro a s t
  rfl

theorem descend (h : Seamless (readDisk w.val)) (r : (source d j e).Ready (lift D d j w)) :
    (Panel.Family d j).Ready e w := by
  have z := (over D d j e w).descend (names D d j e w h) r
  rw [original] at z
  exact z

end Address

end Wiring

end
end WeakUnits.Cells.Plane
