module
public import Geometry.StringSimplices
public import Geometry.LargeDiagrams
public import WeakUnits.RezkHomotopyEquivalence

@[expose] public section

/-! # The relative nerve in each horizontal degree as a Mathlib nerve -/

namespace WeakUnits.Geometry.Strings
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
universe u v
variable {C D : Ordinary.Relative.{u,v}} {m n k l : ℕ}

open CutMaps.Nerve (ordinal)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

abbrev level (C : Ordinary.Relative.{u,v}) (k : ℕ) :=
  Large.nerve (Tamsamani.layer (Rezk.nerve C) k)

def toNerve (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative] (k : ℕ) :
    level C k ≅ CategoryTheory.nerve (Diagrams C k) :=
  NatIso.ofComponents (fun a =>
    (correspondence (C := C) (n := a.unop.len) (k := k)).toIso) (by
      intro a b d
      apply ConcreteCategory.hom_ext
      intro x
      exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

def rowMap (F : Ordinary.RelFun C D) (k : ℕ) : level C k ⟶ level D k :=
  Large.induced (Rezk.levelMap (Rezk.nerveMap F) k)

theorem natural (F : Ordinary.RelFun C D) (k : ℕ) :
    rowMap F k ≫ (toNerve D k).hom =
      (toNerve C k).hom ≫ CategoryTheory.nerveMap (send F k) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  exact on_functors F (n := n.unop.len) (k := k) x

def horizontal (C : Ordinary.Relative.{u,v}) {a b : SimplexCategory}
    (d : a ⟶ b) : level C b.len ⟶ level C a.len where
  app _ := ↾fun x => Rezk.pull (Rezk.ordinalMap (Tamsamani.Delta.ident _))
    (Rezk.ordinalMap (Large.delta d)) x
  naturality _ _ _ := rfl

theorem horizontal_square {a b : SimplexCategory} (d : a ⟶ b) :
    horizontal C d ≫ (toNerve C a.len).hom =
      (toNerve C b.len).hom ≫ CategoryTheory.nerveMap (restrict C d) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

end
end WeakUnits.Geometry.Strings
