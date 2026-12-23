module
public import WeakUnits.AlphabetComparison

@[expose] public section

/-! # Free extensions over arbitrary lower-dimensional strict layers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Theta.Positive.PureSite Diagram
namespace FreeSource
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next} {W : Layer V.next}

def one (G : (objects O).Ends → Type) : System initial (site 1) :=
  grow (by decide) (constant (free (objects O).next G) (site 0))

def two (G : U.Ends → Type) : System initial (site 2) :=
  grow (by decide) (grow (by decide) (constant (free U.next G) (site 0)))

def three (G : V.Ends → Type) : System initial (site 3) :=
  grow (by decide) (grow (by decide) (grow (by decide) (constant (free V.next G) (site 0))))

def four (G : W.Ends → Type) : System initial (site 4) :=
  grow (by decide) (grow (by decide) (grow (by decide) (grow (by decide)
    (constant (free W.next G) (site 0)))))

def letters₁ (G : (objects O).Ends → Type) : Alphabet (one G) (Sigma G) :=
  (Alphabet.base (objects O).next G).step (by decide)

def letters₂ (G : U.Ends → Type) : Alphabet (two G) (Sigma G) :=
  ((Alphabet.base U.next G).step (by decide)).step (by decide)

def letters₃ (G : V.Ends → Type) : Alphabet (three G) (Sigma G) :=
  (((Alphabet.base V.next G).step (by decide)).step (by decide)).step (by decide)

def letters₄ (G : W.Ends → Type) : Alphabet (four G) (Sigma G) :=
  ((((Alphabet.base W.next G).step (by decide)).step (by decide)).step (by decide)).step (by decide)

theorem connected₂ (G : U.Ends → Type) (p : Alphabet.Word (two G))
    (h : ¬ (letters₂ G).generated p) :
    ∃ i, Obstruction.Connected (PureSite.Term.presentations p).Hom i :=
  (letters₂ G).components p h

theorem connected₃ (G : V.Ends → Type) (p : Alphabet.Word (three G))
    (h : ¬ (letters₃ G).generated p) :
    ∃ i, Obstruction.Connected (PureSite.Term.presentations p).Hom i :=
  (letters₃ G).components p h

end FreeSource

end Native
end
end WeakUnits.Cells
