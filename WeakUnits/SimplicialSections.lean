module
public import WeakUnits.RecoverLocalSystem

@[expose] public section

/-! # From cartesian diagrams to local systems on the category of simplices -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}
namespace SimplexIndex

open Ordinary (Relative RelFun)
variable {D E F : Values S}

theorem change_ext {p q : Change D E} (e : ∀ x, p.val x = q.val x) : p = q := by
  cases p
  cases q
  congr 1
  exact funext e

def same (D : Values S) : Change D D := ⟨fun _ => identity _,fun _ _ => rfl⟩

def chain (f : Change D E) (g : Change E F) : Change D F where
  val x := (f.val x).thenMap (g.val x)
  natural u t := (congrArg (g.val _).app (f.natural u t)).trans (g.natural u _)

def systems (S : Simp) : Relative.{1,0} where
  Obj := {D : Values S // Good D}
  Hom M N := Change M.val N.val
  one M := same M.val
  mul := chain
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ x, HEquiv (f.val x)

theorem laws (S : Simp) : Rezk.WeakLaws (systems S) where
  compose u v x := (u x).comp (v x)
  cancel v w x := HEquiv.cancel_right (v x) (w x)

theorem ids (S : Simp) : Rezk.Kan.MG.Ids (systems S) :=
  fun _ _ => ⟨identity _,.refl _,.refl _⟩

theorem fibrant_columns (M : Diagram S) : Columns M.space :=
  fun _ => object_kan (source_fibrant M.fibrant) _

def read (S : Simp) : RelFun (diagrams S) (systems S) where
  obj M := ⟨fibres M.map,(fibre_system M.map).mpr
    ⟨fibrant_columns M,local_of_cartesian M.cartesian⟩⟩
  map f := induced f.val f.property
  one _ := rfl
  mul _ _ := rfl
  weak {M N} f h x := on_stalk f.val f.property M.fibrant N.fibrant (h x.1) x.2

theorem read_iff {M N : Diagram S} (f : M.Hom N) :
    (systems S).weak ((read S).map f) ↔ (diagrams S).weak f :=
  ⟨fun h n => on_column f.val f.property M.fibrant N.fibrant (fun x => h ⟨n,x⟩),
    (read S).weak f⟩

end SimplexIndex
end Total
end
end WeakUnits.Theta.Bisimplex
