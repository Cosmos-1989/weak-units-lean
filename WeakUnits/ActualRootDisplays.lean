module
public import WeakUnits.ResolvePresentationRoots

@[expose] public section

/-! # The incidence graph on the original presentation objects -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

variable {D : Type} {k : Nat} {R : Signature D k} {G : D → Type}

open Theta.Positive.PureSite
open Diagram Punctured
namespace Resolution
variable {N : System initial.{0} (site n)} {L : Alphabet N (Sigma G)}
    (W : Resolution R G L.name)

def systemOf : Display (free R G) :=
  close (W.strip (Punctured.top N))

def cell (x : Alphabet.Word N) : Sigma (free R G).X := W.read ⟨PUnit.unit,x⟩

theorem one : Function.Injective W.cell := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj (W.injective h)).2

theorem computes (p : All (pureNerve N)) :
    W.systemOf.total p = W.cell p.1 := W.total (Punctured.top N) p

theorem generator (x : Alphabet.Word N) :
    L.generated x ↔ ∃ g : G (W.cell x).1, includeGen R g = (W.cell x).2 := by
  constructor
  · rintro ⟨i,rfl⟩
    have u : W.cell (L.letter i) = ⟨i.1,includeGen R i.2⟩ := W.letter i
    rw [u]
    exact ⟨i.2,rfl⟩
  rintro ⟨g,e⟩
  let i : Sigma G := ⟨_,g⟩
  exact ⟨i,W.one ((W.letter i).trans (congrArg (Sigma.mk _) e))⟩

def exhibit {p : Alphabet.Word N} (t : PureSite.Term.Presentation p) :
    W.systemOf.Over (W.cell p) := ⟨⟨p,t⟩,W.computes ⟨p,t⟩⟩

theorem exhaust {p : Alphabet.Word N} (t : W.systemOf.Over (W.cell p)) :
    ∃ z, W.exhibit z = t := by
  rcases t with ⟨⟨q,z⟩,w⟩
  have e := W.one ((W.computes ⟨q,z⟩).symm.trans w)
  change q = p at e
  subst q
  exact ⟨z,rfl⟩

theorem faithful {p : Alphabet.Word N} : Function.Injective (W.exhibit (p := p)) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2

end Resolution
end
end WeakUnits.Cells.Native.RootGraph
