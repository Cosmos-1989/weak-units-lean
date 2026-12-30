module
public import WeakUnits.ActualRootRoutes
public import WeakUnits.ConnectedPresentations

@[expose] public section

/-! # Cuts and paths in every degree up to four -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

variable {D : Type} {k : Nat} {R : Signature D k} {G : D → Type}

open Theta.Positive.PureSite
open Diagram Punctured FreeSource
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next} {W : Layer V.next}

def edges (G : (objects O).Ends → Type) : Resolution (objects O).next G (letters₁ G).name :=
  (Resolution.base _ G).step (by decide)

def faces (G : U.Ends → Type) : Resolution U.next G (letters₂ G).name :=
  ((Resolution.base _ G).step (by decide)).step (by decide)

def volumes (G : V.Ends → Type) : Resolution V.next G (letters₃ G).name :=
  (((Resolution.base _ G).step (by decide)).step (by decide)).step (by decide)

def topCells (G : W.Ends → Type) : Resolution W.next G (letters₄ G).name :=
  ((((Resolution.base _ G).step (by decide)).step (by decide)).step (by decide)).step (by decide)

open PureSite.Term (Presentation HasRoutes)

def Exact {Y : SetPre (siteCat n)} (L : PureSite.Term.Cell Y → Prop) :=
  ∀ p, (¬ L p ↔ Nonempty (Presentation p)) ∧ (¬ L p ↔ HasRoutes p)

theorem exact_of_resolution {N : System initial.{0} (site n)} {L : Alphabet N (Sigma G)}
    (q : Resolution R G L.name) : Exact L.generated := by
  intro p
  have f : ¬ L.generated p → PureSite.Term.HasRoutes p := by
    intro h
    obtain ⟨⟨i⟩,g⟩ := (q.punctured _).mp h
    exact ⟨i,g i⟩
  have k : Nonempty (Presentation p) → ¬ L.generated p := by
    rintro ⟨t⟩
    obtain ⟨v,⟨g⟩⟩ := q.systemOf.cut ⟨p,t⟩
    rw [q.generator,admits]
    exact ⟨v,(q.systemOf.value v).symm.trans ((q.systemOf.active g).trans (q.computes ⟨p,t⟩))⟩
  exact ⟨⟨fun h => ((q.punctured _).mp h).1,k⟩,⟨f,fun ⟨i,_⟩ => k ⟨i⟩⟩⟩

end
end WeakUnits.Cells.Native.RootGraph
