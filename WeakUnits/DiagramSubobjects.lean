module
public import WeakUnits.EnrichedFibrancy
public import WeakUnits.VerticalInclusion

@[expose] public section

/-! # Simplicial subdiagrams and the union defining a pushout product -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

structure Subdiagram (P : Space W) where
  obj : ∀ x, Pasting.Sub (P.obj x)
  stable : ∀ {x y n} (f : C.hom x y) (w : W.has f) {t : (P.obj y).obj n},
    (obj y).has t → (obj x).has ((P.act f w).app t)

namespace Subdiagram
variable (A : Subdiagram P)

def diagram : Space W where
  obj x := (A.obj x).toSimp
  act f h := ⟨fun t => ⟨_,A.stable f h t.property⟩,fun u t => Subtype.ext ((P.act f h).natural u t.val)⟩
  ident _ := Subtype.ext (P.ident _)
  comp f g h k _ := Subtype.ext (P.comp f g h k _)

def embed : Mor A.diagram P := ⟨fun x => (A.obj x).incl,fun _ _ _ => rfl⟩

theorem monic : A.embed.Monic :=
  fun _ _ {_ _} e => Subtype.ext e

theorem localTest (h : ∀ x, Vertical.Anodyne (A.obj x).asPart) : A.embed.Local := by
  intro x
  apply Vertical.Anodyne.change (h x)
  intro n t
  constructor
  · exact fun k => ⟨⟨t,k⟩,rfl⟩
  rintro ⟨s,rfl⟩
  exact s.property

end Subdiagram

namespace Box
variable (a : Mor P Q) (i : Map K L)

def domain : Subdiagram (Q.tensor L) where
  obj x := Pasting.Boxes.union (a.val x).range i.range
  stable := by
    rintro x y n f w t (⟨z,e⟩|e)
    · exact .inl ⟨(P.act f w).app z,(a.natural f w z).trans (congrArg (Q.act f w).app e)⟩
    exact .inr e

theorem local_left (h : a.Local) : (domain a i).embed.Local :=
  (domain a i).localTest (fun x => Pasting.Boxes.left (h x) _)

theorem local_right (h : VerticalTest i) : (domain a i).embed.Local :=
  (domain a i).localTest (fun _ => Pasting.Boxes.right _ h)

end Box

end Positive
end WeakUnits.Theta
