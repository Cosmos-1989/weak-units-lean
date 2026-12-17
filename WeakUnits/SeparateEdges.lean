module
public import WeakUnits.EdgeFamilies

@[expose] public section

/-! # Recovering one family per column from coherent labels with constant joints -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

open Bar (nerve)
variable {A} {N : Nat}

def edgeLabel (s : (barBase A F S).Section n)
    (p : Bar.String (AtEdge F (S := S) j) m) (u : Arrow m n) :
    (P.obj (susp (F.obj p.first.val.val.src.2))).obj m :=
  (s.cone.val (p.post (Bar.forget _ _)) u).item ⟨j,p.first.property⟩

def edgeCone (s : (barBase A F S).Section n) (j : Fin S.len) :
    Bar.Cone ((Slice.diagram F (S.slot j) ((SpaceEdge P).pull F)).reindex (takeEdge F j))
      (simplex n) where
  val p u := edgeLabel s p u
  natural v p u := congrArg (fun z => Record.item z ⟨j,p.first.property⟩)
    (s.cone.natural v (p.post (Bar.forget _ _)) u)

def FixedAt (s : (barBase A F S).Section n) (t : (A.key S.len).space.obj n) :=
  (forgetBars A F S).induce.map.app s = (constantJoints A F S).map.app t

variable {s : (barBase A F S).Section n} {t : (A.key S.len).space.obj n}

theorem fixedAt_val (e : FixedAt s t) (p : Bar.String (Intervals F S) m) (u : Arrow m n) :
    (s.cone.val p u).key = ((constantJoints A F S).map.app t).cone.val p u :=
  congrArg (fun z : (jointBase A F S).Section n => z.cone.val p u) e

def separate (e : FixedAt s t) : (families A F S).space.obj n :=
  ⟨t,fun j => ⟨(A.adjacent S.len j).app t,edgeCone s j,by
    intro m p u
    let q := p.post (Bar.forget _ _)
    let l : Col q.first := ⟨j,p.first.property⟩
    exact ((s.cone.val q u).fits l).trans (congrArg (tips A l).app (fixedAt_val e q u))⟩,
    fun _ => rfl⟩

theorem recover_fixed (e : FixedAt s t) : (combine A F S).map.app (separate e) = s :=
  Bar.Diagram.Base.Section.ext (congrArg (Bar.Diagram.Base.Section.value (A := jointBase A F S)) e).symm
    (Bar.Cone.ext fun p u => Record.ext (fixedAt_val e p u).symm (fun _ => rfl))

theorem combine_range (s : (barBase A F S).Section n) :
    (Over.preimage (forgetBars A F S).induce (constantJoints A F S).map.range).has s ↔
      (combine A F S).map.range.has s := by
  constructor
  · rintro ⟨t,e⟩
    exact ⟨separate (t := t) (s := s) e.symm,recover_fixed _⟩
  rintro ⟨b,rfl⟩
  exact ⟨b.key,rfl⟩

end
end Rect
end Positive
end WeakUnits.Theta
