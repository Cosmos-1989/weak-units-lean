module
public import WeakUnits.MarkedRestriction
public import WeakUnits.CompletedNerves

@[expose] public section

/-! # Maps out of the completed classifying diagram versus weak-arrow-inverting functors -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
open CutMaps.Nerve (ordinal)
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {Z : Space.{1} 1} {K : Space.{1} 0}

abbrev marks (C : Relative.{1,0}) : (ordinary C).pt edge 0 → Prop := marked

abbrev inverting (C : Relative.{1,0}) (Z : Space.{1} 1) := functors (marks C) Z

def restriction (h : Ids C) (Z : Space.{1} 1) :
    Hom (MapSpace (nerve C) Z) (inverting C Z) :=
  markedPre (into (includeNerve h) (marks C) Z (fun _ => image h))

theorem mapping (h : Ids C) (d : Fibrant Z) (w : Intervals Z) :
    Trivial (restriction h Z) :=
  let a := @into (ordinary C) (nerve C) (includeNerve h) (marks C) Z (fun _ => image h)
  marked_trivial (mono_include h) d a (marked_criterion a
    (fun g e => extend_marked h d w g e) (detect_marked h d w))

def localize (h : Ids C) := (includeNerve h).comp (CSS.insert C)

theorem localizes_arrows (h : Ids C) (x : (ordinary C).pt edge 0) (e : marks C x) :
    Weak (CSS.presentation C) ((localize h).app x) :=
  (image h e).map (CSS.insert C)

theorem localize_natural (F : RelFun C D) (h : Ids C) (k : Ids D) :
    (localize h).comp (CSS.induced F) = (onOrdinary F).comp (localize k) := rfl

def localizedPre (h : Ids C) (Z : Space.{1} 1) :
    Hom (MapSpace (CSS.presentation C) Z) (inverting C Z) :=
  markedPre (into (localize h) (marks C) Z (localizes_arrows h))

theorem compose_trivial {A B D : Space.{1} n} {i : Hom A B} {j : Hom B D}
    (a : Trivial i) (b : Trivial j) : Trivial (i.comp j) := by
  intro t k x y e
  obtain ⟨v,l,r⟩ := b t k (x.comp i) y e
  obtain ⟨w,h,q⟩ := a t k x v l.symm
  exact ⟨w,h,(congrArg (fun z => Hom.comp z j) q).trans r⟩

theorem completed (h : Ids C) (d : CSS.Complete Z) (w : Intervals Z) :
    Trivial (localizedPre h Z) :=
  compose_trivial (CSS.presentation_property C d) (mapping h d.fibrant w)

end MG

end
end WeakUnits.Rezk.Kan
