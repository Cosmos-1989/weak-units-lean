module
public import WeakUnits.UniversalSets
public import WeakUnits.FreeFillers

@[expose] public section

/-! # Injective mapping properties on the full index category -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

abbrev whole (X : Pre C) := restrict (Wide.all C) X
abbrev asMor (a : Transform X Y) := arrow (Wide.all C) a

def diagram (P : Space (Wide.all C)) : Pre C where
  obj := P.obj
  act f := P.act f trivial
  ident := P.ident
  comp f g := P.comp f g trivial trivial

def transform {P Q : Space (Wide.all C)} (f : Mor P Q) :
    Transform (diagram P) (diagram Q) :=
  ⟨f.val,fun a => f.natural a trivial⟩

theorem injective (k : InjectiveFibrant T) : Fibrant (whole T) := by
  intro P Q a i t u
  obtain ⟨w,r⟩ := k (transform a) i t (transform u)
  exact ⟨asMor w,congrArg (arrow (Wide.all C)) r⟩

theorem to_full (k : Fibrant (whole T)) : InjectiveFibrant T := by
  intro P Q a i t u
  obtain ⟨w,r⟩ := k (asMor a) i t (asMor u)
  exact ⟨transform w,congrArg transform r⟩

theorem kan {f : Transform X Y} (a : Mono f) (k : InjectiveFibrant T) :
    KanFibration (f.into T) := by
  intro K U V i h u v e
  let d := unrestricted X T
  let b := unrestricted Y T
  obtain ⟨s,l,r⟩ := Fibrant.maps_kan (injective k) (a := asMor f) a i h
    (u.post b.to) (v.post d.to) (congrArg (fun z => z.post d.to) e)
  exact ⟨s.post b.inv,congrArg (fun z => z.post b.inv) l,congrArg (fun z => z.post d.inv) r⟩

theorem into_equiv {f : Transform X Y} (a : ∀ x, HEquiv (f.val x)) (k : InjectiveFibrant T) :
    HEquiv (f.into T) :=
  ((HEquiv.of_iso (unrestricted Y T)).comp
    (Mor.into_equiv (f := asMor f) a (Fibrant.strong (injective k)))).comp
      (HEquiv.of_iso (unrestricted X T).symm)

end
end Entire
end Positive
end WeakUnits.Theta
