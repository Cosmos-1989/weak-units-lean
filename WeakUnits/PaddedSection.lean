module
public import WeakUnits.PaddedEquivalence

@[expose] public section

/-! # Restriction along a section of a padded shape is a trivial fibration -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

theorem ComponentsOf.incl_kan (h : Closed U) : KanFibration U.incl := by
  intro X P Q i w p q e
  let a : Map Q.toSimp K := ⟨fun t => q.val t.val t.property,fun u t => q.natural u t.val t.property⟩
  have j : ∀ {n} (t : Q.toSimp.obj n), U.has (a.app t) := by
    apply detect (S := Boxes.within P Q) w h
    intro n t z
    exact (congrArg U.has (val_eq e t.val z)).mp (p.val t.val z).property
  exact ⟨⟨fun t v => ⟨_,j ⟨t,v⟩⟩,fun u t v => Subtype.ext (q.natural u t v)⟩,
    PartialMap.ext fun t v => Subtype.ext (val_eq e t v).symm,rfl⟩

end WeakUnits.Pasting
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

def entry (p : Hom A S) : Term S := ⟨A,p,trivial⟩

theorem section_tf (k : Adequate T) (t : InjectiveFibrant T) {p : Hom A S}
    (h : Padded p) (s : Hom S A) (v : mul s p = Theta.unit S) :
    TrivialFibration ((sub T (entry p)).incl.thenMap (T.act s)) := by
  have a : KanFibration (sub T (entry p)).incl := Pasting.ComponentsOf.incl_kan (closed (disk C) T (entry p))
  have b : KanFibration (T.act s) := Entire.Saturation.fibration (C := wreath C) (x := S) (y := A) p s T v t
  apply (Pasting.KanFibration.trivial_iff (Bar.Diagram.NatMap.kan_seq a b)).mpr
  have c := Repetition.padding k (entry p) p (Theta.unit S) h (Increasing.ident _) (Theta.right p)
  apply HEquiv.cancel_left c
  have e : (Repetition.fill (a := entry p) (p := p) (d := Theta.unit S) T (Increasing.ident _) (Theta.right p)).thenMap
      ((sub T (entry p)).incl.thenMap (T.act s)) = Pasting.identity (T.obj S) :=
    Pasting.Map.ext fun x => (T.comp _ _ _).trans
      ((congrArg (fun f => (T.act f).app x) v).trans (T.ident _))
  exact HEquiv.transport (.of_eq e.symm) ⟨Pasting.identity _,.refl _,.refl _⟩

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
