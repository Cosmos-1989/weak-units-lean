module
public import WeakUnits.UnitComparison

@[expose] public section

/-! # Reading any globular fibre recursively inside an iterated hom -/
namespace WeakUnits.Theta.Positive.Outer
open Site Strings Collapse.Wreath Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Pasting.Arc (fibre atEnd)
open Pasting.Fillers (Acyclic Level between)
open Action (atPair hom)
noncomputable section
variable {C : Cat} {n m d : Nat} {X : Pre (wreath C)}

namespace UnitPaths

open Rect.Multi (Top)
variable {z w : C.Obj}

namespace Globe

def Bounded (n : Nat) (K : Simp) := KanObject K ∧ Level n K

theorem via {K L : Simp} (i : SimpIso K L) (v : Bounded n L) : Bounded n K :=
  ⟨Pasting.KanFibration.domain (TrivialFibration.kan i.trivial) v.1,Level.of_trivial i.trivial v.1 v.2⟩

def fixed (Y : Pre C) (f : Bool → C.hom z w) (t : (Y.obj w).obj 0) : Simp where
  obj m := {u : (Y.obj w).obj m // ∀ e, (Y.act (f e)).app u =
    (Y.obj z).constant ((Y.act (f e)).app t) m}
  act g t := ⟨(Y.obj w).act g t.val,fun e => by
    rw [(Y.act _).natural,t.property e]
    exact (Y.obj _).constant_natural _ _⟩
  ident t := Subtype.ext ((Y.obj _).ident t.val)
  comp u v t := Subtype.ext ((Y.obj _).comp u v t.val)

def ends (C : Cat) (e : Bool) : (wreath C).hom (pt C) (susp C.pt) :=
  if e then Strings.target C.pt else Strings.source C.pt

def bottom (X : Pre (wreath C)) (t : (arr X).obj 0) :
    SimpIso (fixed X (ends C) t) (Action.space X ((dom X).app t) ((cod X).app t)) where
  to := ⟨fun u => ⟨u.val,u.property false,u.property true⟩,fun _ _ => rfl⟩
  inv := ⟨fun u => ⟨u.val,fun e => by cases e; exact u.property.1; exact u.property.2⟩,
    fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

variable (f : Bool → C.hom z w) (t : (X.obj (susp w)).obj 0)

abbrev src := (Action.srcMap X w).app t
abbrev dst := (Action.dstMap X w).app t

def inner : ((hom X (src t) (dst t)).obj w).obj 0 :=
  ⟨t,((ob X).constant_zero _).symm,((ob X).constant_zero _).symm⟩

abbrev suspended := fixed X (fun i => up (f i)) t

theorem fits (s : (suspended f t).obj m) : (atPair X (src t) (dst t) w).has s.val := by
  have h := (((hom X (src t) (dst t)).obj z).constant
    (((hom X (src t) (dst t)).act (f false)).app (inner t)) m).property
  exact ⟨(src_res (K := X.level m) (f false) s.val).symm.trans
    ((congrArg (Action.srcMap X z).app (s.property false)).trans h.1),
    (dst_res (K := X.level m) (f false) s.val).symm.trans
      ((congrArg (Action.dstMap X z).app (s.property false)).trans h.2)⟩

def descend : SimpIso (suspended f t) (fixed (hom X (src t) (dst t)) f (inner t)) where
  to := ⟨fun s => ⟨⟨s.val,fits f t s⟩,fun j => Subtype.ext (s.property j)⟩,fun _ _ => rfl⟩
  inv := ⟨fun s => ⟨s.val.val,fun j => congrArg Subtype.val (s.property j)⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem all {Y : Pre (theta n)} (k : CompleteSegal Y) (u : Top Y)
    (i : Fin n) (t : (Y.obj (Disks.pair n i).high).obj 0) :
    Bounded (n - (i.val+1)) (fixed Y (Disks.pair n i).faces.face t) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      change Bounded (n+1 - 1) (fixed Y (ends (theta n)) t)
      exact via (bottom Y t) ⟨object_kan (k.hom _ _).fibrant.injective _,hom_level k u _ _⟩
    | succ i =>
      change (Y.obj (susp (Disks.pair n i).high)).obj 0 at t
      rw [Fin.val_succ,Nat.succ_sub_succ_eq_sub]
      apply via (descend (X := Y) (Disks.pair n i).faces.face t)
      exact ih (k.hom _ _) (Top.homs k u _ _) i (inner t)

end Globe

end UnitPaths
end
end WeakUnits.Theta.Positive.Outer
