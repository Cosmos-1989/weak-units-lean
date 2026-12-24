module
public import WeakUnits.DistinctAddresses

@[expose] public section

/-! # Occurrence separation on the actual pure nerve in degree two -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {C : Type} {G K L : U.Ends → Type} {D : Widths U}
    {x y z t u v : Tile G} {a b c r s : Tile K} {i₀ i₁ o₀ o₁ h k : List C}

namespace Wiring

namespace Address
variable {l m n r s : Forest} {α : Name} {D : Widths U}

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Native.Diagram Native.FreeSource
open Band Panel
variable {p q : Alphabet.Word (two G)} (D : Widths U)

def name (p : Alphabet.Word (two G)) : Alphabet.Word (two (Tagged G)) :=
  disk (label D (readDisk p))

theorem read_name (p : Alphabet.Word (two G)) : readDisk (name D p) = label D (readDisk p) := rfl

theorem forget_name (p : Alphabet.Word (two G)) : (erase G).word (name D p) = p :=
  read_inj (((erase G).disk _).trans (forget D _))

theorem separated (p : Alphabet.Word (two G)) : Distinct (readDisk (name D p)) :=
  distinct D _

theorem marked_factors {q : Alphabet.Word (two (Tagged G))}
    (h : PureSite.Term.Factor (pureNerve (two (Tagged G))) q (name D p)) :
    Distinct (readDisk q) :=
  fun α => Nat.le_trans (through_factors (times G α) h) (separated D p α)

theorem same_area (p : Alphabet.Word (two G)) : area (readDisk (name D p)) = area (readDisk p) :=
  (area_erase _).symm.trans (congrArg area (forget D _))

theorem same_branches (p : Alphabet.Word (two G)) :
    number D (readDisk (name D p)) = number D (readDisk p) :=
  (branches_erase _ _).symm.trans (congrArg (number D) (forget D _))

theorem generator_iff (p : Alphabet.Word (two G)) :
    (letters₂ (Tagged G)).generated (name D p) ↔ (letters₂ G).generated p := by
  rw [area_generated,area_generated,same_area]

theorem naming (h : Seamless (readDisk p)) :
    PureSite.Term.Naming (erase G).nerve (name D p) :=
  (projection D G).lifts.naming (by rw [read_name,forget]; exact h) (visible D _)

theorem unique_lift {X : (siteCat 2).Obj} (high : ¬ PureSite.low 2 X)
    (s : (pureNerve (two G)).obj X) (t : PureSite.Term.total high s = p)
    (h : Seamless (readDisk p)) :
    ∃ u : (pureNerve (two (Tagged G))).obj X,
      PureSite.Term.total high u = name D p ∧ (erase G).nerve.app u = s ∧
        ∀ v, PureSite.Term.total high v = name D p → (erase G).nerve.app v = s → v = u := by
  have k := naming D h
  obtain ⟨u,a,b⟩ := k.lift high s (t.trans (forget_name D p).symm)
  exact ⟨u,a,b,fun v c d => k.unique high _ _ c a (d.trans b.symm)⟩

end Address

end Wiring

end
end WeakUnits.Cells.Plane
