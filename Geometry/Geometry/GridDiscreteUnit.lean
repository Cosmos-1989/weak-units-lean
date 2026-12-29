module
public import Geometry.GridFibrantSection

@[expose] public section

/-! # The discrete inclusion and the recursive completion in the full model category -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open ObjectProperty (homMk)

theorem local_inclusion :
    tests (unrestricted n) ≤ tests (truncatedGrid n) := by
  intro F G u h
  exact Sites.Recognition.monotone (P := unrestricted n) (Q := truncatedGrid n)
    (fun _ c => c.1) (indexedMap u) h

theorem unit_weak (F : Diagrams n) : tests (truncatedGrid n) ((unit n).app F) :=
  local_inclusion _ ((unrestricted_test _).mpr (unit_tested F))

abbrev supplied (n : ℕ) := Categories.functor (R n).toFun ⋙ forgetSpaces n
abbrev raw (n : ℕ) := forgetSets n ⋙ j n

def insert (n : ℕ) : raw n ⟶ supplied n :=
  Functor.whiskerLeft (raw n) (unit n) ≫ eqToHom (Multi.factorization n).symm

theorem insert_weak (n : ℕ) (x : Categories.Base (tamsamani n)) :
    tests (truncatedGrid n) ((insert n).app x) := by
  let := structureOn (truncatedGrid n)
  apply (weak _ _).mp
  rw [insert,NatTrans.comp_app]
  have : WeakEquivalence ((Functor.whiskerLeft (raw n) (unit n)).app x) :=
    (weak (truncatedGrid n) _).mpr (unit_weak ((raw n).obj x))
  infer_instance

def change (n : ℕ) : Change (discrete n) (completed n) where
  val X := (insert n).app ⟨X⟩
  weak X := insert_weak n ⟨X⟩
  natural {X Y} f := (insert n).naturality (X := ⟨X⟩) (Y := ⟨Y⟩) f

theorem discrete_inverses (n : ℕ) : DiagramInverses (discrete n) (back n) := by
  have w := completed_inverses n
  have e := Zigzag.rev (Zigzag.step (change n))
  exact ⟨fun I u => .join (w.1 I u) ((e.pre u).post (back n)),.join w.2 (e.pre (back n))⟩

end Models
end
end WeakUnits.Geometry.Multi.Global
