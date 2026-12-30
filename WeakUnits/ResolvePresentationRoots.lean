module
public import WeakUnits.CoverByActualCuts

@[expose] public section

/-! # Reading the total and the binary cuts throughout a free tower -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

variable {D : Type} {k : Nat} {R : Signature D k} {G : D → Type}

/-- Removing columns reaches a free layer without changing the ambient
objects or the active arrows between them. Only the total is unpacked. -/
structure Resolution (R : Signature D k) (G : D → Type) {N : System S (site n)}
    (name : Sigma G → CellsAt N) where
  read : CellsAt N → Sigma (free R G).X
  injective : Function.Injective read
  letter : ∀ u, read (name u) = ⟨u.1,includeGen R u.2⟩
  strip : ∀ {T : Type} {E : T → T → Type}, Frame N E → Frame (constant (free R G) (site 0)) E
  total : ∀ {T : Type} {E : T → T → Type} (F : Frame N E) (z : T),
    (strip F).read z = read (F.read z)

namespace Resolution

def base (S : Signature B d) (G : B → Type) :
    Resolution S G (Alphabet.base S G).name where
  read x := x
  injective := fun _ _ e => e
  letter _ := rfl
  strip F := F
  total _ _ := rfl

def step {N : System A.next (site n)} {L : Alphabet N (Sigma G)}
    (W : Resolution R G L.name) (h : d < 4) : Resolution R G (L.step h).name where
  read x := W.read (Alphabet.unpack h N x)
  injective := by
    intro x y e
    have v := congrArg (Alphabet.pack h N) (W.injective e)
    rwa [Alphabet.pack_unpack,Alphabet.pack_unpack] at v
  letter u := W.letter u
  strip F := W.strip F.inner
  total F z := W.total F.inner z

end Resolution

end
end WeakUnits.Cells.Native.RootGraph
