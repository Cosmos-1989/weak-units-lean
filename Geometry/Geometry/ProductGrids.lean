module
public import Geometry.WeakStrings

@[expose] public section

/-! # The relative grid as a functor on the product of two finite ordinals -/

namespace WeakUnits.Geometry.Strings
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
universe u v
variable {C D : Ordinary.Relative.{u,v}} {m n k l : ℕ}

open CutMaps.Nerve (ordinal)
abbrev Tableau (C : Ordinary.Relative.{u,v}) (n k : ℕ) :=
  Rezk.Grid C (ordinal n) (ordinal k)

abbrev Diagram (C : Ordinary.Relative.{u,v}) (n k : ℕ) :=
  Fin (n+1) × Fin (k+1) ⥤ Base C

def grid (x : Tableau C n k) : Diagram C n k where
  obj a := ⟨x.val.atPos a.1 a.2⟩
  map f := x.val.act (leOfHom f.1) (leOfHom f.2)
  map_id a := x.val.unit a.1 a.2
  map_comp f g := (x.val.law (leOfHom f.1) (leOfHom g.1)
    (leOfHom f.2) (leOfHom g.2)).symm

def vertical (F : Diagram C n k) := ∀ ⦃a b : Fin (n+1)⦄ (h : a ⟶ b) (i : Fin (k+1)),
    weak C ((Functor.curry.obj F).map h |>.app i)

theorem grid_vertical (x : Tableau C n k) : vertical (grid x) :=
  fun _ _ h i => x.property (leOfHom h) i

def table (F : Diagram C n k) (h : vertical F) : Tableau C n k :=
  ⟨{ atPos := fun a i => (F.obj (a,i)).val
     act := fun p q => F.map (homOfLE p,homOfLE q)
     unit := fun a i => F.map_id (a,i)
     law := fun {a b c i j l} p q r s =>
       (F.map_comp (X := (a,i)) (Y := (b,j)) (Z := (c,l))
         (homOfLE p,homOfLE r) (homOfLE q,homOfLE s)).symm },
    fun p i => h (homOfLE p) i⟩

theorem table_grid (x : Tableau C n k) : table (grid x) (grid_vertical x) = x := by
  rfl

theorem grid_table (F : Diagram C n k) (h : vertical F) : grid (table F h) = F :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

theorem grid_injective : Function.Injective (grid (C := C) (n := n) (k := k)) := by
  intro x y e
  have t (F G : Diagram C n k) (a : vertical F) (b : vertical G) (d : F = G) :
      table F a = table G b := by
    cases d
    rfl
  exact t _ _ (grid_vertical x) (grid_vertical y) e

def asFunctors : Tableau C n k ≃ {F : Diagram C n k // vertical F} where
  toFun x := ⟨grid x,grid_vertical x⟩
  invFun y := table y.val y.property
  left_inv x := table_grid x
  right_inv y := Subtype.ext (grid_table y.val y.property)

end
end WeakUnits.Geometry.Strings
