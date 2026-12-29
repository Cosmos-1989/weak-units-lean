module
public import WeakUnits.HornFamilies

@[expose] public section

/-! # A classifier for families with specified simplicial labels -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

open Theta.Site (simplexMap)

def codes (Z : Simp) : Simp where
  obj n := {F : Family (simplex n) Z // Fills (fst F)}
  act f a := ⟨pull a.val (simplexMap f),fills_pull a.property _⟩
  ident _ := rfl
  comp _ _ _ := rfl

def name (F : Family X Z) (h : Fills (fst F)) : Map X (codes Z) where
  app {m} x :=
    let f : Map (simplex m) X := ⟨fun u => X.act u x,fun u v => (X.comp u v x).symm⟩
    ⟨pull F f,fills_pull h f⟩
  natural u x := by
    refine Subtype.ext (Sub.ext ?_)
    intro k s
    change F.has (X.act s.1 (X.act u x),s.2) ↔ F.has (X.act (s.1.comp u) x,s.2)
    exact Iff.of_eq (congrArg (fun t => F.has (t,s.2)) (X.comp s.1 u x))

def universal (Z : Simp) : Family (codes Z) Z where
  has {m} a := a.1.val.has (Arrow.ident m,a.2)
  stable u a h := a.1.val.stable u h

theorem compute (F : Family X Z) (h : Fills (fst F)) :
    pull (universal Z) (name F h) = F := by
  refine Sub.ext ?_
  intro m s
  change F.has (X.act (Arrow.ident m) s.1,s.2) ↔ F.has s
  exact Iff.of_eq (congrArg (fun t => F.has (t,s.2)) (X.ident s.1))

theorem decipher (a : Map X (codes Z)) (x : X.obj n) (u : Arrow k n) (v : Z.obj k) :
    (pull (universal Z) a).has (X.act u x,v) ↔ (a.app x).val.has (u,v) := by
  change (a.app (X.act u x)).val.has (Arrow.ident k,v) ↔ _
  rw [a.natural]
  rfl

theorem unique (a b : Map X (codes Z))
    (e : pull (universal Z) a = pull (universal Z) b) : a = b := by
  apply Map.ext
  intro n x
  apply Subtype.ext
  apply Sub.ext
  rintro k ⟨u,v⟩
  exact (decipher a x u v).symm.trans (e.symm ▸ decipher b x u v)

end
end WeakUnits.Pasting.Horn.Classifier
