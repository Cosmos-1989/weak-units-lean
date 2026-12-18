module
public import WeakUnits.InjectiveChange
public import WeakUnits.IsomorphicFibres

@[expose] public section

/-! # A fixed-vertex equivalence identifies the pullback along the map of objects -/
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

open Pasting.Fork (pair)
abbrev entries (V : Simp) (S : Shape C) := pi (fun _ : Vtx S.len => V)
def tags (S : Shape C) : Map ((obj q).obj S) (entries V S) where
  app x := x.tag 0
  natural _ _ := rfl

def applyEach (S : Shape C) : Map (entries V S) (corners X S) :=
  Pasting.Families.map (fun _ => q)

theorem commutes (x : ((obj q).obj S).obj n) :
    (tips X S).app (((forget q).val S).app x) = (applyEach q S).app ((tags q S).app x) :=
  funext fun j => (x.atTag 0 j).symm

def paired (S : Shape C) : SimpIso ((obj q).obj S)
    (Pasting.Fork.obj (tips X S) (applyEach q S)) where
  to := pair ((forget q).val S) (tags q S) (commutes q)
  inv := ⟨fun t => ⟨t.fst,fun _ => t.snd,fun _ j => congrFun t.meet.symm j⟩,
    fun _ _ => rfl⟩
  left x := Labels.ext rfl fun i _ => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  right _ := rfl

theorem tags_kan (k : KanFibration (tips X S)) : KanFibration (tags q S) := by
  intro K U V i
  exact kan_seq (TrivialFibration.kan (paired q S).trivial)
    (Pasting.MappingPath.right_kan (q := applyEach q S) k) i

def induced (f : Transform X Y) : Transform X (obj (f.val (pt C))) :=
  decorate _ f (Pasting.identity _) rfl

theorem cartesian (h : FixedEquiv f) (u : KanObject (ob X))
    (k : KanFibration (tips X S)) (l : KanFibration (tips Y S)) :
    HEquiv ((induced f).val S) := by
  let r := f.val (pt C)
  have c : KanObject (corners X S) := Pasting.Families.kan (fun _ => u)
  apply Pasting.MappingPath.by_fibres (tips X S) (tags r S)
    (g := Pasting.identity _) (fun _ => rfl) k (tags_kan r l) c c
    (HEquiv.of_iso (Pasting.Over.reflexive _))
  intro z
  have e : HEquiv (Pasting.Over.map (tags r S) (tips Y S) (commutes r)
      (show (applyEach r S).app z = (atTips f S).app z from rfl)) :=
    .of_trivial (Pasting.Over.trivial _ _ _ _ (paired r S).trivial)
  exact HEquiv.cancel_right e (h S z)

theorem through_paths (h : FixedEquiv f) (u : KanObject (ob X))
    (k : KanFibration (tips X S)) (l : InjectiveFibrant Y) (L : Support C) :
    HEquiv (((induced f).thenMap (insert (f.val (pt C)))).val S) :=
  (cartesian h u k (tips_kan l L S)).comp (change_equiv _ (inj_vertices l L S))

end Change

end
end Unital

end Positive
end WeakUnits.Theta
