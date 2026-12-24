module
public import WeakUnits.FactorWeight

@[expose] public section

/-! # Relative comparison on the entire subpresheaf with at most one branch -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Native.Diagram Theta.Positive.PureSite Native.FreeSource
variable {p q : Alphabet.Word (two G)}

variable (B : Widths U)

def few (G : U.Ends → Type) (x : Alphabet.Word (two G)) := number B (readDisk x) ≤ 1

theorem closed_few (G : U.Ends → Type) : PureSite.Term.Closed (few B G) :=
  fun _ _ h k => Nat.le_trans (nonincrease (branches B G) h) k

theorem includes_few (G : U.Ends → Type) : ∀ ⦃x⦄, (letters₂ G).generated x → few B G x := by
  rintro _ ⟨⟨w,g⟩,rfl⟩
  change number B (Tile.symbol g) ≤ 1
  simp only [number,Weight.single,branches]
  split <;> decide

abbrev smallFamily (G : U.Ends → Type) := Family (closed_few B G) (includes_few B G)

theorem relative_few {Y : Pre (siteCat 2)} (k : SegalFibrant (system 2) Y)
    (e : Fin 2 → (space (PureSite.Term.sections (closed_few B G)) Y).obj 0) :
    (smallFamily B G).Relative e :=
  (smallFamily B G).contractible_presentations e k
    (fun w => small B w.property.2 w.property.1)

variable {D : Alphabet.Word (two G) → Prop} (d : PureSite.Term.Closed D)
    (i : ∀ ⦃x⦄, (letters₂ G).generated x → D x)
    {Y : Pre (siteCat 2)} (e : Fin 2 → (space (PureSite.Term.sections d) Y).obj 0)

theorem relative_small (k : SegalFibrant (system 2) Y)
    (l : ∀ w, D w → few B G w) : (Family d i).Relative e :=
  (Family d i).contractible_presentations e k
    (fun w => small B w.property.2 (l w.val w.property.1))

theorem remaining (k : Target 2 Y) (l : ∀ w : (Family d i).New, Seamless (readDisk w.val) →
    2 ≤ number B (readDisk w.val) → (Family d i).ExistsAt e w) : (Family d i).Relative e := by
  apply (Family d i).induction e k.fibrant.injective
  intro w
  by_cases q : Seamless (readDisk w.val)
  · rcases Nat.lt_or_ge (number B (readDisk w.val)) 2 with a|a
    · intro g v L W
      exact ((Family d i).stage w).path_contraction _ _ v k.fibrant
        (Classical.choice (small B w.property.2 (Nat.le_of_lt_succ a))) W
    exact (Family d i).from_existence e k ((letters₂ G).connected d i w) (l w q a)
  exact automatic d i e B k.fibrant w q

end Panel

end
end WeakUnits.Cells.Plane
