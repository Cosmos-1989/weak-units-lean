module
public import WeakUnits.PlanarSubstitution

@[expose] public section

/-! # The action of a planar substitution on all substrings and column presentations -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band
variable {G K L : U.Ends → Type}

namespace Subst
variable (f : Subst G K) {x y z : Tile G}

open Panel
variable {X : (theta 1).Obj} {P Q : Profile 1} {R : Profile 2}
    {s t : Strip G X} {l m u : Nat} {p : Alphabet.Word (two G)}

def strip (s : Strip G X) : Strip K X :=
  ⟨s.wall,(f.bandMap.atShape X).val _ s.val⟩

theorem on_boxes (s : Strip G X) (i : Fin (Shape.len X)) : boxes (f.strip s) i = f.act (boxes s i) := rfl

theorem on_portion (s : Strip G X) (h : l < u) (w : u ≤ Shape.len X) :
    portion (f.strip s) h w = f.act (portion s h w) :=
  congrArg (Piece.mk _) (Native.String.read_map (p := Step.ident U) f.baseMap
    (by decide) s.val h w (selected X _ _)).symm

theorem on_total (s : Strip G P.shape) : result P (f.strip s) = f.act (result P s) :=
  f.on_portion s P.positive (Nat.le_refl _)

def panel (r : Label G R) : Label K R := ⟨r.wall,(f.system.atShape R.shape).val _ r.val⟩

theorem on_column (s : Strip G P.shape) :
    f.panel (column P s) = column P (f.strip s) :=
  (column_of _ _).symm

theorem on_panel (r : Label G R) : product (f.panel r) = f.act (product r) :=
  congrArg (readDisk (G := K)) (f.system.natural _ R.pos r.val).symm

def picture (x : Picture p) : Picture (f.word p) :=
  ⟨x.shape,x.large,f.panel x.label,(f.on_panel x.label).trans (congrArg f.act x.value)⟩

theorem actual (x : Picture p) : (f.picture x).actual =
    (PureSite.Term.change f.nerve p).obj x.actual := rfl

theorem seamless (h : Seamless (f.act x)) : Seamless x :=
  fun _ _ k => h (f.products k)

/-- Lifting labelled factorizations of the total product uniquely, on a
    class stable under taking either factor. -/
structure Lifts (f : Subst G K) (good : Tile G → Prop) : Prop where
  closed : ∀ {x y z}, Vt x y z → good z → good x ∧ good y
  exists_pair : ∀ {x y z}, Vt x y (f.act z) → good z →
    ∃ a b, Vt a b z ∧ f.act a = x ∧ f.act b = y
  unique : ∀ {x y a b z}, Vt x y z → Vt a b z → good z →
    f.act x = f.act a → f.act y = f.act b → x = a ∧ y = b

end Subst

end
end WeakUnits.Cells.Plane
