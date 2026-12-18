module
public import WeakUnits.TravelFront

@[expose] public section

/-! # Marked paths admit a trivial relative initial-value map -/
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

open Bisimplex (diag diagMap)
open Bisimplex.Constant (initial fixed)
open Transport (side admits)
open Pasting.Fork (Pair)

theorem project_eq {y : ((obj (represent S) T).obj m).obj n} {x : (front S T m).obj n}
    (e : y.restr (top (frame S m)) = join x) :
    ((projection S T).val m).app y = x.snd.val :=
  Label.ext fun t _ => (Label.at_eq e _ ((attach S m).land () t)).trans ((joined x).2 () t)

theorem init_eq {y : ((bundle S T).obj m).obj n} {x : (front S T m).obj n}
    (e : y.val.restr (top (frame S m)) = join x) :
    (initial (bundle S T) m).app y = x.fst := by
  apply Subtype.ext
  apply Label.ext
  intro A t _
  let u : (board S m).obj A := (t.1,t.2.comp (Arrow.pick 0))
  have w : (strip (represent S) (side m 0)).has u := fun _ _ => rfl
  exact (Label.at_eq e _ ((attach S m).old u w)).trans ((Label.at_eq (joined x).1 _ w).trans
    (x.fst.val.congr _ _ (Prod.ext rfl (Arrow.ext fun i h =>
      (Nat.eq_zero_of_le_zero (t.2.bound i h)).symm))))

theorem first_trivial (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (m) :
    TrivialFibration (Bisimplex.Constant.relative (restriction S T) m) := by
  have d := Transport.point k S (Nat.zero_le m)
  rw [Transport.rim_eq] at d
  intro K A B i p q e
  obtain ⟨r,l,w⟩ := d.choose_spec i (q.post (gluing S T m))
    (fun t h => good (q.val t h)) (p.post ((incl (represent S) T).val m))
    (PartialMap.ext fun t h => (union_full (p.val t h)).trans (congrArg join (Pasting.val_eq e t h)))
  have right {n} (t : K.obj n) (h : B.has t) :
      ((projection S T).val m).app (r.val t h) = (q.val t h).snd.val :=
    project_eq (Pasting.val_eq w t h)
  let v : PartialMap B ((bundle S T).obj m) :=
    ⟨fun t h => ⟨r.val t h,detect_vertices
      ((congrArg (permitted (vertices S) T m).has (right t h)).mpr (q.val t h).snd.property)⟩,
     fun u t h => Subtype.ext (r.natural u t h)⟩
  exact ⟨v,PartialMap.ext fun t h => Subtype.ext (Pasting.val_eq l t h),
    PartialMap.ext fun t h => Pasting.Fork.Pair.ext (b := q.val t h)
      (a := (Bisimplex.Constant.relative (restriction S T) m).app (v.val t h))
      (init_eq (y := v.val t h) (Pasting.val_eq w t h))
      (Subtype.ext (right t h))⟩

theorem fibre_equiv (k : SegalFibrant B₀.wreathSystem T)
    (z : ((lists S T).obj 0).obj 0) :
    HEquiv (Bisimplex.Constant.embed (fixed (restriction S T) z)) :=
  Bisimplex.Constant.on_fixed (vertex_injective k S) (project_kan k S) (first_trivial k S) z

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
