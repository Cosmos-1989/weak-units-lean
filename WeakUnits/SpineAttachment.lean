module
public import WeakUnits.PastingMonos

@[expose] public section

/-! # Attaching one horizontal simplex over an exact intersection -/

namespace WeakUnits.Rezk.Kan.MG.Inner
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row rowMap spine)
open PastingMonos (UnionSquare)
variable {m n k l r : Nat} {p q : Shape 1} {X : Space.{1} 1}
    {A B : Part (row n)} {S : Part (row m)} {c : Delta m n}

def Exact (X : Space.{1} 1) (A : Part (row n)) := Trivial (restrict (incl A) X)

theorem initial (d : CSS.Complete X) (n : Nat) : Exact X (spine n) :=
  ((CSS.tests _).mp d).2.1 _

theorem cancel (d : CSS.Complete X) (f : Hom A.obj B.obj) (e : f.comp (incl B) = incl A)
    (u : Exact X A) (h : Trivial (restrict f X)) : Exact X B := by
  have l : Invertible ((restrict (incl B) X).comp (restrict f X)) := by
    change Invertible (restrict (f.comp (incl B)) X)
    rw [e]
    exact Trivial.invertible u
  obtain ⟨s,p,q⟩ := h.invertible.cancel_right l
  exact (d.fibrant.restriction B).trivial s (fun a => p.pre a) q.symm

structure Attach (A B : Part (row n)) (c : Delta m n) (S : Part (row m)) : Prop where
  mono : Function.Injective c.app
  old : ∀ {p : Shape 1} {k} (t : Delta p.1 n), A.has (p := p) (k := k) t → B.has (p := p) (k := k) t
  new : ∀ {p : Shape 1} {k} (t : Delta p.1 m), B.has (p := p) (k := k) (t.comp c)
  hit : ∀ {p : Shape 1} {k} (t : Delta p.1 m), A.has (p := p) (k := k) (t.comp c) ↔ S.has (p := p) (k := k) t
  all : ∀ {p : Shape 1} {k} (t : Delta p.1 n), B.has (p := p) (k := k) t →
    A.has (p := p) (k := k) t ∨ ∃ u : Delta p.1 m, u.comp c = t

namespace Attach
variable (a : Attach A B c S)

def earlier (a : Attach A B c S) : Hom A.obj B.obj :=
  ⟨fun x => ⟨x.val,a.old _ x.property⟩,fun _ _ _ => rfl⟩

def added (a : Attach A B c S) : Hom (row m) B.obj :=
  ⟨fun x => ⟨x.comp c,a.new x⟩,fun _ _ _ => rfl⟩

def overlap (a : Attach A B c S) : Hom S.obj A.obj :=
  ⟨fun x => ⟨x.val.comp c,(a.hit _).mpr x.property⟩,fun _ _ _ => rfl⟩

theorem square : UnionSquare a.overlap (incl S) a.earlier a.added where
  left _ _ _ _ e := by
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  right _ _ _ _ e := row_mono a.mono _ _ (congrArg Subtype.val e)
  comm := rfl
  meet {p k} x y e := by
    have b : x.val = y.comp c := congrArg Subtype.val e
    exact ⟨⟨y,(a.hit y).mp (b ▸ x.property)⟩,Subtype.ext b.symm,rfl⟩
  cover x := by
    rcases a.all x.val x.property with h|⟨y,e⟩
    · exact .inl ⟨⟨x.val,h⟩,rfl⟩
    exact .inr ⟨y,Subtype.ext e⟩

include a in
theorem propagate (d : CSS.Complete X) (h : Exact X A) (u : Exact X S) : Exact X B :=
  cancel d a.earlier rfl h (a.square.change u)

end Attach

end
end WeakUnits.Rezk.Kan.MG.Inner
