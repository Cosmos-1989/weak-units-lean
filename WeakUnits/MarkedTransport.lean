module
public import WeakUnits.MarkedSelection

@[expose] public section

/-! # Row lifting for equivalence diagrams over a family of moving vertices -/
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

open Transport (Can rim rim_eq admits)

theorem border_lifts (w : Pasting.Below U (Pasting.full _))
    (d : Can T (rim S U) (full _)) (n) :
    Pasting.Lifts (rowMap (restriction S T) n) w := by
  rw [rim_eq] at d
  intro p q h
  let a := points S
  let c := borderCell (point_mono S) U
  let b := q.val (Arrow.ident m) trivial
  have z : c.Agrees (decode (original p)) (fun _ => b.val) := by
    rintro A ⟨⟩ t l
    have e : (original p).post (rowMap (projection S T) n) = (original q).restr w :=
      congrArg (fun v => PartialMap.post v (rowMap (incl (vertices S) T) n)) h
    exact (Label.at_eq (Pasting.val_eq e t.2 l) (t.1,Arrow.ident _) trivial).trans
      (Label.at_eq (exhibit q) t trivial)
  obtain ⟨r,⟨cr,dr⟩,_⟩ := c.pushout _ _ z
  have good (u : Arrow 0 n) : admits (border a U) T ((Site.space (border a U) T).act u r) := by
    rintro ⟨f,v⟩ g y
    let i : Vtx S.len := ⟨f.outer.first,Nat.succ_le_succ (f.outer.bound _ _)⟩
    have e : r.val (f,v) g = b.val.val (x := susp C.pt) (i,v) trivial :=
      (r.congr g (c.land () (i,v)) (Prod.ext (constant_iff f y) rfl)).trans (dr () (i,v))
    exact (congrArg (fun t => Invertible (ground T) ((arr T).act u t)) e).mpr (b.property i v u)
  obtain ⟨y,l⟩ := choose (Exists.choose_spec d) r good
  have left : y.restr (top (strip (represent S) U)) = decode (original p) :=
    (congrArg (fun m => Label.restr m c.old) l).trans cr
  have right : ((projection S T).val m).app y = b.val :=
    Label.ext fun t _ => (Label.at_eq l _ (c.land () t)).trans (dr () t)
  let v : ((core (represent S) T).obj m).obj n :=
    ⟨y,detect_vertices ((congrArg (permitted (vertices S) T m).has right).mpr b.property)⟩
  refine ⟨showAll v,original_injective ?_,original_injective ?_⟩
  · exact (congrArg encode left).trans (encode_decode (original p))
  exact (congrArg (encode (U := Pasting.full _)) (right.trans (exhibit q).symm)).trans
    (encode_decode (original q))

theorem vertex_fills (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (n : Nat) :
    Pasting.Horn.Fills (rowMap (restriction S T) n) :=
  fun _ _ l h => border_lifts _ (Transport.all_horns k S l h) n

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
