module
public import WeakUnits.GlobularCutResolutions

@[expose] public section

/-! # Connected presentations are intrinsic under relabelling -/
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

open PureSite.Term (Cell Presentation change inverseChange routes_iff)
variable {X Y : SetPre (siteCat n)} {K : Cell X → Prop} {L : Cell Y → Prop}

theorem present_iff (u : SetIso X Y) (p : Cell X) :
    Nonempty (Presentation p) ↔ Nonempty (Presentation (u.to.app p)) :=
  ⟨fun ⟨t⟩ => ⟨(change u.to p).obj t⟩,fun ⟨t⟩ => ⟨(inverseChange u p).obj t⟩⟩

theorem Exact.transport (s : Exact K) (u : SetIso X Y) (m : ∀ p, K p ↔ L (u.to.app p)) :
    Exact L := by
  intro q
  have e := m (u.inv.app q)
  rw [u.right] at e
  rw [← e]
  exact ⟨(s _).1.trans (present_iff u.symm q).symm,(s _).2.trans (routes_iff u.symm q).symm⟩

theorem exact_1 (G : (objects O).Ends → Type) : Exact (letters₁ G).generated :=
  exact_of_resolution (edges G)

theorem exact_2 (G : U.Ends → Type) : Exact (letters₂ G).generated :=
  exact_of_resolution (faces G)

theorem exact_3 (G : V.Ends → Type) : Exact (letters₃ G).generated :=
  exact_of_resolution (volumes G)

theorem exact_4 (G : W.Ends → Type) : Exact (letters₄ G).generated :=
  exact_of_resolution (topCells G)

end
end WeakUnits.Cells.Native.RootGraph
