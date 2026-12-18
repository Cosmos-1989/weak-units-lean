module
public import WeakUnits.PrismPieces

@[expose] public section

/-! # The overlap with the previous part of a prism is a section of the projection -/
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

namespace Tile
variable (P : Tile S j) {f : Hom A S} {t : Arrow A.len 1}

def decode (a : Above j f t) (l : Left j f t) := (P.represent a l).choose

theorem first (a : Above j f t) (l : Left j f t) :
    mul (P.decode a l) P.proj = f := (P.represent a l).choose_spec.1

theorem second (a : Above j f t) (l : Left j f t) :
    (P.decode a l).outer.comp P.tick = t := (P.represent a l).choose_spec.2

theorem natural (a : Above j f t) (l : Left j f t) (g : Hom D A) :
    P.decode (a.pre g) (l.pre g) = mul g (P.decode a l) := by
  apply P.unique
  · rw [P.first,Theta.assoc,P.first]
  exact (P.second _ _).trans (congrArg g.outer.comp (P.second a l).symm)

def face : Hom S P.obj :=
  P.decode (diagonal_above (Theta.unit S) j).lower (diagonal_left (Theta.unit S) j)

theorem face_id : mul P.face P.proj = Theta.unit S := P.first _ _

theorem face_time : P.face.outer.comp P.tick = time S.len j := P.second _ _

theorem meet (a : Above (j+1) f t) (l : Left j f t) :
    P.decode a.lower l = mul f P.face := by
  apply P.unique
  · rw [P.first,Theta.assoc,P.face_id,Theta.right]
  exact (P.second _ _).trans ((diagonal a l).symm.trans
    (congrArg f.outer.comp P.face_time.symm))

theorem face_lifts (k : Adequate T) (v : InjectiveFibrant T) :
    TrivialFibration ((sub T (entry P.proj)).incl.thenMap (T.act P.face)) :=
  section_tf k v P.padded _ P.face_id

theorem marked {g : Hom (susp C.pt) P.obj} (l : (mul g P.proj).outer.last =
    (mul g P.proj).outer.first) (s : (T.obj P.obj).obj n)
    (h : (sub T (entry P.proj)).has s) :
    (Outer.one T).saturation.has ((T.act g).app s) := by
  by_cases u : g.outer.last = g.outer.first
  · have b := constant_iff g u
    have r := (congrArg (fun f => (T.act f).app s) b).trans (T.comp _ _ _).symm
    exact (congrArg (Outer.one T).saturation.has r).mpr (Pasting.Map.sat _ _)
  have v : Increasing g.outer := by
    intro i k hi hk z
    obtain rfl : i = 0 := by change k ≤ 1 at hk; omega
    obtain rfl : k = 1 := by change k ≤ 1 at hk; omega
    exact Nat.lt_of_le_of_ne g.outer.first_le (Ne.symm u)
  exact h () _ ⟨g,⟨v,fun _ _ _ => trivial⟩,constant_iff _ l⟩

end Tile

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
