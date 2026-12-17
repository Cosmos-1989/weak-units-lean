module
public import WeakUnits.Allocation

@[expose] public section

/-! # Isomorphisms of thin categories -/
namespace WeakUnits.CutMaps
variable {X Y Z : Thin}

structure OrderIso (X Y : Thin) where
  to : X.Obj → Y.Obj
  reflect : ∀ x y, X.le x y ↔ Y.le (to x) (to y)
  inj : Function.Injective to
  onto : ∀ y, ∃ x, to x = y

namespace OrderIso
variable (F : OrderIso X Y)

def forward : Map X Y := ⟨F.to,fun e => (F.reflect _ _).mp e⟩

noncomputable def inv (y) := (F.onto y).choose

theorem right (y) : F.to (F.inv y) = y := (F.onto y).choose_spec
theorem left (x) : F.inv (F.to x) = x := F.inj (F.right _)

noncomputable def symm : OrderIso Y X where
  to := F.inv
  reflect x y := by rw [F.reflect,F.right,F.right]
  inj := fun {x y} h => (F.right x).symm.trans ((congrArg F.to h).trans (F.right y))
  onto x := ⟨_,F.left x⟩

noncomputable def backward : Map Y X := F.symm.forward

def trans (G : OrderIso Y Z) : OrderIso X Z where
  to x := G.to (F.to x)
  reflect _ _ := (F.reflect _ _).trans (G.reflect _ _)
  inj := fun {_ _} h => F.inj (G.inj h)
  onto z := by
    obtain ⟨y,rfl⟩ := G.onto z
    obtain ⟨x,rfl⟩ := F.onto y
    exact ⟨x,rfl⟩

def refl (X : Thin) : OrderIso X X := ⟨id,fun _ _ => Iff.rfl,fun {_ _} h => h,fun y => ⟨y,rfl⟩⟩

end OrderIso
end WeakUnits.CutMaps

namespace WeakUnits.Cutting.Assembly
open CutMaps Join Words Interval
variable {C G : Type} {M : Model G C} {K : Book M} {a : C} {B : Thin}
   {S : Allocation B} (U : Assembly K a S) {A : Category C} (H : Attached K A)

abbrev Decorated := Σ b, U.Entries A b
noncomputable def pack (p : U.Decorated (A := A)) : U.Bundle.Obj :=
  ⟨p.1,U.flags H p.2⟩

theorem pack_inj : Function.Injective (U.pack H) := by
  rintro ⟨b,p⟩ ⟨c,q⟩ h
  obtain ⟨rfl,t⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk b) (U.inj H (eq_of_heq t))

theorem pack_onto (t : U.Bundle.Obj) : ∃ p, U.pack H p = t := by
  rcases t with ⟨b,v⟩
  obtain ⟨p,rfl⟩ := U.onto H (b := b) v
  exact ⟨⟨b,p⟩,rfl⟩

end WeakUnits.Cutting.Assembly
