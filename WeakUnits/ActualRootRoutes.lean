module
public import WeakUnits.ActualRootDisplays

@[expose] public section

/-! # Returning paths to the punctured presentation category -/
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

open Obstruction
variable {p : Alphabet.Word N}

def recover (t : W.systemOf.Over (W.cell p)) : PureSite.Term.Presentation p :=
  Classical.choose (W.exhaust t)

theorem recover_exhibit (x : PureSite.Term.Presentation p) : W.recover (W.exhibit x) = x :=
  W.faithful (Classical.choose_spec (W.exhaust _))

def edge {x y : W.systemOf.Over (W.cell p)} (e : W.systemOf.edge x y) :
    (PureSite.Term.presentations p).Hom (W.recover x) (W.recover y) := by
  change W.systemOf.edge (W.exhibit (W.recover x)) (W.exhibit (W.recover y))
  have g (z : W.systemOf.Over (W.cell p)) : W.exhibit (W.recover z) = z :=
    Classical.choose_spec (W.exhaust z)
  rw [g,g]
  exact e

def pull {x : W.systemOf.Over (W.cell p)} :
    ∀ {y}, Route W.systemOf.edge x y →
    Route (PureSite.Term.presentations p).Hom (W.recover x) (W.recover y)
  | _, .start => .start
  | _, .next t e => .next (pull t) (W.edge e)
  | _, .prev t e => .prev (pull t) (W.edge e)

include W in
theorem punctured (x : Alphabet.Word N) :
    ¬ L.generated x ↔ Nonempty (PureSite.Term.Presentation x) ∧
      ∀ p, Connected (PureSite.Term.presentations x).Hom p := by
  rw [W.generator, presentations W.systemOf]
  constructor
  · rintro ⟨⟨t⟩,h⟩
    refine ⟨⟨W.recover t⟩,fun p q => ?_⟩
    obtain ⟨r⟩ := h (W.exhibit p) (W.exhibit q)
    have e := W.pull r
    erw [W.recover_exhibit p,W.recover_exhibit q] at e
    exact ⟨e⟩
  rintro ⟨⟨t⟩,_⟩
  have k := W.computes ⟨x,t⟩
  obtain ⟨v,⟨f⟩⟩ := W.systemOf.cut ⟨x,t⟩
  apply (presentations W.systemOf (W.cell x).2).mp
  exact (admits _).mpr ⟨v,(W.systemOf.value v).symm.trans ((W.systemOf.active f).trans k)⟩

end Resolution
end
end WeakUnits.Cells.Native.RootGraph
