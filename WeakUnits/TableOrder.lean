module
public import WeakUnits.UniquePanelMaps

@[expose] public section

/-! # The order on all labelled two-dimensional tables -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

variable {a b c : Table x}

theorem exhibits (D : Widths U) (v w : Picture p) (f : Ref v.label w.label)
    (g : Ref w.label v.label) : v = w := by
  have l : Split (C := theta 2) f.map :=
    ⟨g.map,congrArg Ref.map (thin D (g.seq f) (Ref.one w.label))⟩
  have r : Split (C := theta 2) g.map :=
    ⟨f.map,congrArg Ref.map (thin D (f.seq g) (Ref.one v.label))⟩
  have k := ((thetaClosed 2).rigid l (Nat.le_antisymm
    ((thetaClosed 2).lower l) ((thetaClosed 2).lower r))).1
  rcases v with ⟨X,q,s,h⟩
  rcases w with ⟨Y,t,u,z⟩
  have eq {V W : Profile 2} : V.shape = W.shape → V = W :=
    by cases V; cases W; intro e; cases e; rfl
  obtain rfl : X = Y := eq k
  have e : f.map = (theta 2).unit X.shape :=
    eq_of_heq ((thetaClosed 2).rigid l rfl).2
  have id {m : (theta 2).hom X.shape X.shape} (j : (site 2).has m)
      (e : m = (theta 2).unit X.shape) : Panel.restrict (X := X) m j u = u := by
    subst m
    exact (Ref.one u).eq
  obtain rfl : s = u := f.eq.symm.trans (id f.pos e)
  rfl

theorem refl (a : Table x) : Tiling.Refines a a := by
  obtain ⟨A,rfl⟩ := tables a
  exact (refines_iff A A).mpr ⟨Ref.one _⟩

theorem trans (f : Tiling.Refines a b) (g : Tiling.Refines b c) : Tiling.Refines a c := by
  obtain ⟨A,rfl⟩ := tables a
  obtain ⟨B,rfl⟩ := tables b
  obtain ⟨C,rfl⟩ := tables c
  obtain ⟨u⟩ := (refines_iff _ _).mp f
  obtain ⟨v⟩ := (refines_iff _ _).mp g
  exact (refines_iff _ _).mpr ⟨u.seq v⟩

theorem antisymm (D : Widths U) (f : Tiling.Refines a b) (g : Tiling.Refines b a) :
    a = b := by
  obtain ⟨A,rfl⟩ := tables a
  obtain ⟨B,rfl⟩ := tables b
  obtain ⟨u⟩ := (refines_iff A B).mp f
  obtain ⟨v⟩ := (refines_iff B A).mp g
  exact congrArg read (exhibits D _ _ u v)

theorem order (D : Widths U) (x : Tile G) :
    (∀ a : Table x, Tiling.Refines a a) ∧
    (∀ a b c : Table x, Tiling.Refines a b → Tiling.Refines b c → Tiling.Refines a c) ∧
    (∀ a b : Table x, Tiling.Refines a b → Tiling.Refines b a → a = b) :=
  ⟨refl,fun _ _ _ => trans,fun _ _ => antisymm D⟩

end
end WeakUnits.Cells.Plane.Tiling
