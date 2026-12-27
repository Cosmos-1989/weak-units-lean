module
public import WeakUnits.PairedTowerCoverage

@[expose] public section

/-! # All pairs of top cells over the projected lower boundaries -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
open CellLevel
namespace TopPairs
variable (P : Span B F)

abbrev fibre (a : J.Obj) (j : Fin 2) : Layer (D a).three.next :=
  ((P.leg j).val a).three.next.pull (B.obj j a).four

/-- All pairs compose componentwise before imposing the lifting condition. -/
def all (a : J.Obj) : Layer (D a).three.next where
  X w := ∀ j : Fin 2, (fibre P a j).X w
  op p x y j := (fibre P a j).op p (x j) (y j)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ p q r s x y z
      exact funext fun j => (fibre P a j).laws.1 p q r s (x j) (y j) (z j)
    intro _ _ _ _ _ _ _ _ _ _ _ lt p q r s t u x y z v
    exact funext fun j => (fibre P a j).laws.2 lt p q r s t u (x j) (y j) (z j) (v j)

def ambient (a : J.Obj) : Four.{0} := {D a with four := all P a}

def toSide (a : J.Obj) (j : Fin 2) : StrictMap (ambient P a) (B.obj j a) :=
  let f := (P.leg j).val a
  ⟨f.obj,f.one,f.two,f.three,⟨fun _ x => x j,fun _ _ _ => rfl⟩⟩

variable {P} (h : LowerPath at₄ P R) {w : (D a).three.Ends}

/-- The witness edge is not part of a 4-cell. -/
def linked (x : (all P a).X w) : Prop :=
  ∃ s : h.Generator a w, s.cell = x

abbrev Cell (a : J.Obj) (w : (D a).three.Ends) :=
  {x : (all P a).X w // linked h x}

def proj (j : Fin 2) (x : Cell h a w) : (fibre P a j).X w := x.val j

theorem bijective (k : InjectiveFibrant (R.obj a)) (c : h.CoversAt) (s : h.SeparatesAt)
    (w : (D a).three.Ends) (j : Fin 2) :
    Function.Injective (proj h (w := w) j) ∧ Function.Surjective (proj h (w := w) j) := by
  constructor
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    exact Subtype.ext (h.determined rims₄ w k s x y j e)
  intro t
  obtain ⟨x,rfl⟩ := h.hits rims₄ w k c j t
  exact ⟨⟨x.cell,x,rfl⟩,rfl⟩

end TopPairs

end
end WeakUnits.Theta.Indexed
