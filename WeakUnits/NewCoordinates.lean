module
public import WeakUnits.SiteIso

@[expose] public section

/-! # Changing the sets of a presheaf at specified objects -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
variable {C D : Cat} {X Y Z : SetPre C} {B : SetPre D}

structure Entry (A : Type) where
  carrier : Type
  read : carrier → A
  write : A → carrier
  restore : ∀ x, read (write x) = x
  back : ∀ x, write (read x) = x

def unchanged (A : Type) : Entry A := ⟨A,id,id,fun _ => rfl,fun _ => rfl⟩

abbrev Table (X : SetPre C) := ∀ x, Entry (X.obj x)

def rename (t : Table X) : SetPre C where
  obj x := (t x).carrier
  res f a := (t _).write (X.res f ((t _).read a))
  ident a := by rw [X.ident,Entry.back]
  comp f g a := by rw [Entry.restore,X.comp]

def read (t : Table X) : SetIso (rename t) X where
  to := ⟨fun {x} => (t x).read,fun _ _ => (t _).restore _⟩
  inv := ⟨fun {x} => (t x).write,by
    intro x y f a
    change _ = (t x).write (X.res f ((t y).read ((t y).write a)))
    rw [Entry.restore]⟩
  left := fun {_} => (t _).back
  right := fun {_} => (t _).restore

def ofIso (e : SetIso Y X) : Table X :=
  fun x => ⟨Y.obj x,e.to.app,e.inv.app,e.right,e.left⟩

theorem rename_iso (e : SetIso Y X) : rename (ofIso e) = Y := by
  cases Y with
  | mk obj res h g =>
    have w : (fun {x y} (f : C.hom x y) (b : obj y) => e.inv.app (X.res f (e.to.app b))) =
        @res := by
      funext x y f b
      rw [e.inv.natural,e.left]
    change SetPre.mk obj _ _ _ = _
    congr

end
end WeakUnits.Theta.Literal
