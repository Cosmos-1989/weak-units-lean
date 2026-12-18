module
public import WeakUnits.IteratedCompleteness
public import WeakUnits.EdgeBorder

@[expose] public section

/-! # Lifting a prescribed edge on a supported sieve relative to both its endpoints -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
open Pasting.Arc (atEnd Still)
variable {Z : Simp}

variable {A : Boundary (restrict W X) Z} {S : Support C} {B : Part (yo (C := C) x)}

open Pasting.Arc (across read read_end read_over inc border)

def arrows (X : Pre C) : NatMap (X.level 1) (power X (Pasting.full (simplex 1))) where
  app := across
  natural f u := PartialMap.ext fun a _ => ((X.act f).natural a u).symm

theorem Good.edge (g : Good A S) (k : S.Supported B) (d : Below (S.core x) B)
    (e : Fin 2 → (X.obj x).obj 0) (p : Label B (X.level 1)) (b : Z.obj 1)
    (h : ∀ j, (A.proj x).app (e j) = atEnd b j)
    (q : ∀ {y} (f : C.hom y x) r, (A.proj y).app (p.val f r) = b)
    (v : ∀ {y} (f : C.hom y x) r i, atEnd (p.val f r) i = (X.act f).app (e i)) :
    ∃ u : (X.obj x).obj 1, (∀ j, atEnd u j = e j) ∧ (A.proj x).app u = b ∧
      ∀ {y} (f : C.hom y x) r, (X.act f).app u = p.val f r := by
  have w : (p.post (arrows X)).post (Site.test X inc) = sections (power X _) B (border e) :=
    Label.ext fun f r => (Pasting.Arc.over (X.act f) e _ (fun i => (v f r i).symm)).symm
  obtain ⟨t,l,a,j⟩ := g.fill B k inc (.inr d) (border e) (p.post (arrows X))
    (across b) (Pasting.Arc.over _ _ _ h)
    (fun f r => PartialMap.ext fun z _ => ((A.proj _).natural z _).trans
      (congrArg (Z.act z) (q f r))) w
  exact ⟨read t,read_end l,read_over a,fun f r => read_over (Label.at_eq j f r)⟩
end
end Boundary
end Positive
end WeakUnits.Theta
