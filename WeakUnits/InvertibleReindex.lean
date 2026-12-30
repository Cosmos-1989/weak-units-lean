module
public import WeakUnits.CoherentCone
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # An isomorphism of indices induces a simplicial isomorphism of coherent limits -/
namespace WeakUnits.Bar.Diagram
open Ordinary Pasting
variable {I J : Category.{0,0}} (P : Diagram J) (F : Fun I J) (G : Fun J I)
    (l : seq F G = ident I) (r : seq G F = ident J)

theorem undo {H : Fun J J} (e : H = ident J) {n} (x : P.limit.obj n) :
    HEq ((P.restrict H).app x) x := by
  subst H
  rfl

def transport {X Y : Simp} (w : X = Y) : Map X Y := by
  subst Y
  exact identity _

theorem transported {X Y : Simp} (w : X = Y) {n} (a : X.obj n) :
    HEq ((transport w).app a) a := by subst Y; rfl

theorem undo_object (r : seq G F = ident J) :
    ((P.reindex F).reindex G).limit = P.limit :=
  congrArg (fun H => (P.reindex H).limit) r

def returnMap (r : seq G F = ident J) : Map (P.reindex F).limit P.limit :=
  ((P.reindex F).restrict G).thenMap (transport (undo_object P F G r))

include r in
theorem return_left {n} (x : P.limit.obj n) :
    (P.returnMap F G r).app ((P.restrict F).app x) = x :=
  eq_of_heq ((transported (undo_object P F G r) _).trans (P.undo r x))

include l r in
theorem return_right {n} (x : (P.reindex F).limit.obj n) :
    (P.restrict F).app ((P.returnMap F G r).app x) = x := by
  have inj : Function.Injective (@((P.reindex F).restrict G).app n) :=
    fun {y z} w => ((P.reindex F).return_left G F l y).symm.trans
      ((congrArg ((P.reindex F).returnMap G F l).app w).trans
        ((P.reindex F).return_left G F l z))
  apply inj
  exact eq_of_heq ((P.undo r ((P.returnMap F G r).app x)).trans
    (transported (undo_object P F G r) _))

def reindexIso (l : seq F G = ident I) (r : seq G F = ident J) :
    SimpIso P.limit (P.reindex F).limit :=
  ⟨P.restrict F,P.returnMap F G r,P.return_left F G r,P.return_right F G l r⟩

end WeakUnits.Bar.Diagram
