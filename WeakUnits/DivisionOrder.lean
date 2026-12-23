module
public import WeakUnits.SeamlessPanels
public import WeakUnits.RunUniqueness

@[expose] public section

/-! # The partial order of actual vertical subdivisions -/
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

open Interval
variable {Q : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

namespace Division
variable {x : Tile G} {a b c : Division x}

def le (a b : Division x) := Nonempty (Refines a.shape b.shape a.labels b.labels)

theorem refl (a : Division x) : le a a :=
  ⟨(as_string (Ref.one (column a.shape a.labels))).choose⟩

theorem trans (f : le a b) (g : le b c) : le a c :=
  ⟨(as_string ((from_string (Classical.choice f)).seq (from_string (Classical.choice g)))).choose⟩

theorem same_shape (e : P.outer.len = Q.outer.len) : P = Q := by
  have a := (OrdinalShape.of_len P.outer).symm.trans
    ((congrArg OrdinalShape.std e).trans (OrdinalShape.of_len Q.outer))
  cases P
  cases Q
  unfold Profile.outer at a
  cases a
  rfl

theorem strict_inv {r : Strip G P.shape} (h : Refines P P s r) : s = r := by
  have e : h.arrow = Pasting.Arrow.ident _ := by
    apply Classical.byContradiction
    intro t
    obtain ⟨i,g⟩ := repeat_slot h.arrow t
    exact Nat.ne_of_lt (h.positive.step i) g
  rcases h with ⟨f,j,k,v⟩
  change f = _ at e
  subst f
  exact v.symm.trans (congrArg (Piece.mk _ (A := Native.String.layer (last G) P.outer))
    (Native.String.along_unit (N := last G) (X := P.outer) (by decide) r.val))

theorem by_size (f : le a b) (g : b.shape.outer.len ≤ a.shape.outer.len) : a = b := by
  rcases a with ⟨P,u,s,e⟩
  rcases b with ⟨Q,v,t,q⟩
  obtain ⟨j⟩ := f
  obtain rfl : P = Q := same_shape (Nat.le_antisymm (Runs.size j.positive) g)
  obtain rfl : s = t := strict_inv j
  rfl

theorem antisymm (f : le a b) (g : le b a) : a = b := by_size f (Runs.size (Classical.choice g).positive)

def category (x : Tile G) : Ordinary.Category.{0,0} where
  Obj := Division x
  Hom a b := PLift (le a b)
  one a := ⟨refl a⟩
  mul f g := ⟨trans f.down g.down⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

end Division

end Panel

end
end WeakUnits.Cells.Plane
