module
public import WeakUnits.MarkedInjective

@[expose] public section

/-! # Reading row labels and extending over simplices with permitted vertices -/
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

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

theorem choose {P : K.obj 0 → Prop} {p : Map L K}
    (h : Pasting.Lifting.Qualified p P) (s : K.obj n)
    (k : ∀ u : Arrow 0 n, P (K.act u s)) : ∃ t, p.app t = s := by
  let f : PartialMap (Pasting.full (simplex n)) K :=
    ⟨fun u _ => K.act u s,fun u v _ => (K.comp u v s).symm⟩
  let i : Pasting.Below (Pasting.empty (simplex n)) (Pasting.full _) := fun _ _ => trivial
  obtain ⟨g,_,r⟩ := h i f (fun u _ => k u)
    ⟨fun _ z => False.elim z,fun _ _ z => False.elim z⟩
    (PartialMap.ext fun _ z => False.elim z)
  exact ⟨g.val (Arrow.ident n) trivial,(Pasting.val_eq r _ trivial).trans (K.ident s)⟩

abbrev original (z : PartialMap U (row (core G T) n)) := z.post (rowMap (incl G T) n)

theorem original_injective {p q : PartialMap U (row (core G T) n)}
    (e : original p = original q) : p = q :=
  PartialMap.ext fun t h => Subtype.ext (Pasting.val_eq e t h)

def showAll (y : ((core G T).obj m).obj n) :
    PartialMap (Pasting.full (simplex m)) (row (core G T) n) where
  val t _ := ((core G T).act t).app y
  natural _ _ _ := rfl

theorem show_eq (y : ((core G T).obj m).obj n) : original (showAll y) =
    encode (U := Pasting.full _) (G := G) (T := T) y.val := rfl

theorem exhibit (q : PartialMap (Pasting.full (simplex m)) (row (core G T) n)) :
    decode (original q) = (q.val (Arrow.ident m) trivial).val := by
  apply Label.ext
  intro A t ht
  exact Label.at_eq (congrArg Subtype.val
    (q.natural t.2 (Arrow.ident m) trivial)) (t.1,Arrow.ident _) trivial

theorem detect_vertices {z : ((obj (represent S) T).obj m).obj n}
    (h : (permitted (vertices S) T m).has (((projection S T).val m).app z)) :
    (permitted (represent S) T m).has z := by
  intro g v u
  let i : Vtx S.len := ⟨g.outer.first,Nat.succ_le_succ (g.outer.bound _ _)⟩
  have t : (points S).app (x := susp C.pt) i = mul ((wreath C).last (susp C.pt)) g :=
    congrArg (mul ((wreath C).last (susp C.pt))) (point_repr g).symm
  have e : (run (T := T) (G := vertices S) i v).app (((projection S T).val m).app z) =
      (run (T := T) (G := represent S) g v).app z := z.congr _ _ (Prod.ext t rfl)
  exact (congrArg (fun a => Invertible (ground T) ((arr T).act u a)) e).mp (h i v u)

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
