module
public import WeakUnits.ReassembleColumns

@[expose] public section

/-! # Strict unital categories and their theta nerves in all finite dimensions -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
variable (P : Tests V n) (h : P.Dense)

include h in
theorem essentially_surjective (K : SetPre (theta (n+1)))
    (k : StrictSegal (Support.thetaSystem (n+1)) K) :
    ∃ A : Enriched V, Nonempty (SetIso K (P.columns A).nerve) := by
  cases PresentationByCategory.recognize K k with
  | succ E e p =>
    let M := HomFamily.realize h p.strict
    exact ⟨M.category h,⟨e.trans (M.isoNerve h).symm⟩⟩

def step : Description (next V) (n+1) where
  view A := (P.columns A).nerve
  map F := (P.send F).nerve
  ident s := P.nerve_id s
  comp F G s := P.nerve_comp F G s
  faithful := P.nerve_faithful h
  full Q := ⟨_,P.encode_decode h Q⟩
  strict A := P.strict_columns A h
  presents K k := P.essentially_surjective h K k

end Tests

/-- The induction starts with sets and uses strict enrichment at every successor. -/
def description : (n : Nat) → Description (strict n) n
  | 0 => Description.discrete
  | n+1 => (description n).tests.step (description n).dense

abbrev shapes (n : Nat) := (description n).tests

abbrev N (X : (strict n).Obj) : SetPre (theta n) := (shapes n).nerve X

theorem density (n : Nat) : (shapes n).Dense := (description n).dense

theorem recognition (K : SetPre (theta n)) :
    StrictSegal (Support.thetaSystem n) K ↔
      ∃ X : (strict n).Obj, Nonempty (SetIso K (N (n := n) X)) := by
  refine ⟨(density n).presents K,?_⟩
  rintro ⟨X,⟨e⟩⟩ x
  exact ((density n).strict X x).transfer e.symm

theorem strict_functors {A B : (strict n).Obj} (q : NatMap (N (n := n) A) (N (n := n) B)) :
    ∃ f : (strict n).Hom A B, (shapes n).map f = q ∧
      ∀ g, (shapes n).map g = q → g = f := by
  obtain ⟨f,e⟩ := (density n).full q
  exact ⟨f,e,fun _ p => (density n).faithful (p.trans e.symm)⟩

end
end WeakUnits.StrictTower
