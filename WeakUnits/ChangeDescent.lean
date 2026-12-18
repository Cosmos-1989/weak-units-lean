module
public import WeakUnits.DecoratedLabels
public import WeakUnits.CartesianCover

@[expose] public section

/-! # Descent of lifting tests containing every vertex -/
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

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting (PartialMap SimpIso)
open Pasting.Arc (fibre)
open Pasting.Families (pi)
open Repetition (ground)
open Bar.Diagram.NatMap (kan_seq)
variable {f : Transform X Y} {B₀ : Support C}

variable {D : SetPre (wreath C)} {P Q : Part D}
    {U L : Pasting.Sub K} {Y : Pre (wreath C)}

open Pasting.Skeleta (boundary attachBoundary)
variable (v : ∀ s : D.obj (pt C), Q.has s → P.has s)

include v in
theorem descend_square (k : KanFibration q) (l : Function.Surjective (@q.app 0))
    (d : Exact (obj q) P Q) (n : Nat) :
    Site.Lifts (test X (attachBoundary n)) d.choose := by
  intro p r e
  let z (s : D.obj (pt C)) (g : Q.has s) :=
    Pasting.BaseChange.Covers.simplex (i := q) ⟨k,l⟩ (p.val s (v s g))
  let a := paint q p (fun s h => (z s (d.choose _ h)).choose)
    (fun s h => (z s (d.choose _ h)).choose_spec)
  let b := paint q r (fun s h => (z s h).choose.restr (attachBoundary n))
    (fun s h => (congrArg (fun p => PartialMap.restr p (attachBoundary n))
      (z s h).choose_spec).trans (Label.at_eq e s (v s h)))
  obtain ⟨t,u,w⟩ := d.choose_spec (attachBoundary n) a b
    (Label.ext fun s h => PartialMap.ext fun x g =>
      Labels.ext (Pasting.val_eq (Label.at_eq e s h) x g) (fun _ _ => rfl))
  exact ⟨unpaint q t,congrArg (unpaint q) u,congrArg (unpaint q) w⟩

include v in
theorem exact_of_cover (k : KanFibration q) (l : Function.Surjective (@q.app 0))
    (d : Exact (obj q) P Q) : Exact X P Q := by
  have h : TrivialFibration (Site.select X d.choose) :=
    Pasting.Skeleta.trivial_iff.mpr fun n =>
      (select_lifts _ _ _).mpr (descend_square q v k l d n)
  exact ⟨d.choose,fun i => (select_lifts _ _ i).mp (h i)⟩

theorem segal_of_cover (u : InjectiveFibrant X) (k : KanFibration q)
    (l : Function.Surjective (@q.app 0)) (d : SegalFibrant B₀.wreathSystem (obj q)) :
    SegalFibrant B₀.wreathSystem X := by
  refine ⟨u,fun S => (exact_mapping _).mp (exact_of_cover q ?_ k l (d.locality S))⟩
  intro s _
  erw [← cover_core B₀ S]
  exact contains_vertex _ _

end Change

end
end Unital

end Positive
end WeakUnits.Theta
