module
public import WeakUnits.IntervalTheorem

@[expose] public section

/-! # Adjoining a characteristic map injective away from its attaching subspace -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {B : Space.{0} n} {X : Space.{v} n} {Y : Space.{w} n} {R : Space.{0} n}
    {f : Hom X Y} {P : Condition B X}

namespace Partial
variable (a : Partial P) (s : Hom R B) (v : Hom R X)

def Outside : Prop :=
  ∀ {p k} (t u : R.pt p k), ¬ (a.pull s).has t → s.app t = s.app u → t = u

def attach (m : a.Outside s) (ok : ∀ {p k} (x : R.pt p k), P (s.app x) (v.app x))
    (e : (incl (a.pull s)).comp v = a.read s) : Partial P where
  graph {p k} x y := a.graph x y ∨ ∃ t : R.pt p k, s.app t = x ∧ v.app t = y
  unique := by
    rintro p k x y z (j|⟨u,rfl,rfl⟩) (l|⟨w,l,rfl⟩)
    · exact a.unique j l
    · subst x
      exact (a.agree s v e j).symm
    · exact a.agree s v e l
    by_cases t : (a.pull s).has w
    · obtain ⟨y,d⟩ := t
      exact (a.agree s v e (t := u) (l ▸ d)).trans (a.agree s v e d).symm
    exact congrArg v.app (m _ _ t l).symm
  stable := by
    rintro p q k l b u x y (j|⟨w,rfl,rfl⟩)
    · exact .inl (a.stable b u j)
    exact .inr ⟨_,s.nat b u w,v.nat b u w⟩
  valid := by
    rintro p k x y (j|⟨w,rfl,rfl⟩)
    · exact a.valid j
    exact ok w

theorem attached (maximal : ∀ b, a.Le b → b.Le a) (m : a.Outside s)
    (ok : ∀ {p k} (x : R.pt p k), P (s.app x) (v.app x))
    (e : (incl (a.pull s)).comp v = a.read s) (x : R.pt p k) :
    (a.pull s).has x :=
  ⟨_,maximal (a.attach s v m ok e) (fun j => .inl j) (.inr ⟨x,rfl,rfl⟩)⟩
end Partial

def InsidePart (U V : Part B) := ∀ {p k} {x : B.pt p k}, U.has x → V.has x

theorem maximal_lift {U : Part B} (k : ∀ (b : Hom B Y) (d : Partial (X := X) (B := B)
    (fun x y => f.app y = b.app x)), InsidePart U (d.pull (Hom.id B)) →
      (∀ e, d.Le e → e.Le d) → ∀ {p k} (x : B.pt p k), (d.pull (Hom.id B)).has x) :
    Lift U f := by
  intro a b e
  let P : Condition B X := fun x y => f.app y = b.app x
  obtain ⟨d,j,r⟩ := (Partial.start (P := P) U a (fun x => app_eq e x)).maximal
  have w : InsidePart U (d.pull (Hom.id B)) := fun {_ _ x} t => ⟨_,j ⟨t,rfl⟩⟩
  let v : Hom B X := {
    app := fun x => (k b d w r x).choose
    nat := fun l s x => d.unique (k b d w r _).choose_spec
      (d.stable l s (k b d w r x).choose_spec) }
  exact ⟨v,Hom.ext (fun x => d.unique (k b d w r _).choose_spec (j ⟨x.property,rfl⟩)),
    Hom.ext fun x => d.valid (k b d w r x).choose_spec⟩

end
end WeakUnits.Rezk.Kan
