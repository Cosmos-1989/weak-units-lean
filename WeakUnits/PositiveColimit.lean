module
public import WeakUnits.CommaActions

@[expose] public section

/-! # The pointwise colimit formula and natural comparison from homotopy colimits -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

structure Cocone (x : C.Obj) (Y : Simp) where
  chart : ∀ y, C.hom x y → Map (P.obj y) Y
  compatible : ∀ {y z n} (u : C.hom x y) (v : C.hom y z) (h : W.has v) (t : (P.obj z).obj n),
    (chart z (C.mul u v)).app t = (chart y u).app ((P.act v h).app t)

noncomputable def charts (x : C.Obj) : Cocone P x ((F.lan P).obj x) where
  chart _ f := ⟨F.place P f,F.vertical P f⟩
  compatible := F.move P

theorem colimit {Y : Simp} (A : Cocone P x Y) :
    ∃ l : Map ((F.lan P).obj x) Y,
      (∀ y (f : C.hom x y), ((F.charts P x).chart y f).thenMap l = A.chart y f) ∧
      (∀ k : Map ((F.lan P).obj x) Y,
        (∀ y (f : C.hom x y), ((F.charts P x).chart y f).thenMap k = A.chart y f) → k = l) := by
  let l : Map ((F.lan P).obj x) Y :=
    ⟨fun s => (A.chart s.target s.index).app s.val,fun u s => (A.chart _ _).natural u s.val⟩
  refine ⟨l,?_,?_⟩
  · intro y f
    apply Pasting.Map.ext
    intro n t
    exact (A.compatible _ _ (F.allowed f) t).symm.trans
      (congrArg (fun a => (A.chart y a).app t) (F.factor f))
  intro k h
  apply Pasting.Map.ext
  rintro n ⟨y,f,v,t⟩
  exact (congrArg k.app (F.place_reduced P v t).symm).trans
    (congrArg (fun j => Map.app j t) (h y f))

variable {P}

def onComma (a : Mor P Q) (x : C.Obj) :
    Bar.Diagram.Hom (diagram P x) (diagram Q x) where
  idx := Bar.ident _
  val s := a.val s.1
  natural f t := a.natural f.val f.pos t

def barMap (a : Mor P Q) : Transform (bar P) (bar Q) where
  val x := (onComma a x).induce
  natural _ _ := rfl

theorem project_natural (a : Mor P Q) :
    (barMap a).thenMap (F.project Q) = (F.project P).thenMap (F.map a) := by
  apply Transform.ext
  intro x n p
  let t := p.obj 0 (Nat.zero_le _)
  exact (F.map_place a t.idx.2 t.val).symm

theorem comparison (n) (P : Space (site n)) :
    ∃ f : Transform (bar P) ((thetaForms n).lan P), ∀ x, Nonempty (Pasting.Contraction (f.val x)) :=
  ⟨(thetaForms n).project P,fun x => ⟨(thetaForms n).retractBar P x⟩⟩

end Forms
end Positive
end WeakUnits.Theta
