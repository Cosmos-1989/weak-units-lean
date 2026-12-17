module
public import WeakUnits.ProperParts
public import WeakUnits.JoinLifting

@[expose] public section

/-!
# Families of vertical parameters

A horizontal section s may have a different space of parameters from
its restrictions. To descend compatible choices we use objectwise
extension against inclusions of nerves of full subpreorders. The test
for these inclusions is entirely vertical and independent of the
horizontal presheaf. Both the parameter pair and all simplicial
operators are retained.
-/
namespace WeakUnits.Theta.Descent
open Site CutMaps CutMaps.Nerve
open Pasting (Simp Arrow Sub PartialMap)

variable {C : Cat} {T : Pre C} {X : SetPre C} {I : Thin}
    {Y : Simp} {U V : Sub Y} {m n : Nat}

def ordinalOp (a : Arrow m n) : Relative.Op m n where
  app i := ⟨a.atV i.val (Nat.le_of_lt_succ i.isLt),Nat.lt_succ_of_le (a.bound _ _)⟩
  mono h := a.mono _ _ _ _ h

def first (s : Simplex I n) : I.Obj := s.app (0 : Fin (n+1))

theorem le_all (s : Simplex I n) (i : (ordinal n).Obj) : I.le (first s) (s.app i) :=
  s.mono (Nat.zero_le _)

def tube (I : Thin) (Y : Simp) : Simp where
  obj k := Simplex I k × Y.obj k
  act f t := (thenMap (ordinalOp f) t.1,Y.act f t.2)
  ident t := Prod.ext rfl (Y.ident t.2)
  comp f g t := Prod.ext rfl (Y.comp f g t.2)

structure Index (X : SetPre C) (I : Thin) where
  allow : ∀ {x}, X.obj x → I.Obj → Prop
  res : ∀ {x y} (f : C.hom x y) (s : X.obj y) (i), allow s i → allow (X.res f s) i

def Index.all (X : SetPre C) (I : Thin) : Index X I :=
  ⟨fun _ _ => True,fun _ _ _ _ => trivial⟩

/-- The marked part at a section contains the whole smaller parameter
and all simplices whose vertices belong to its index set. -/
def domain (Q : Index X I) (U V : Sub Y) {x} (s : X.obj x) : Sub (tube I Y) where
  has t := V.has t.2 ∧ (U.has t.2 ∨ ∀ i, Q.allow s (t.1.app i))
  stable f _ h := ⟨V.stable f h.1,h.2.imp (fun e => U.stable f e) (fun e i => e ((ordinalOp f).app i))⟩

theorem restricts (Q : Index X I) (U V : Sub Y) {x y} (f : C.hom x y) (s : X.obj y) :
    Pasting.Below (domain Q U V s) (domain Q U V (X.res f s)) :=
  fun _ h => ⟨h.1,Or.imp_right (fun e i => Q.res f s _ (e i)) h.2⟩

structure Family (T : Pre C) (Q : Index X I) (U V : Sub Y) where
  atSec : ∀ {x} (s : X.obj x), PartialMap (domain Q U V s) (T.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (s : X.obj y) (t : (tube I Y).obj n) h,
    (atSec (X.res f s)).val t (restricts Q U V f s t h) = (T.act f).app ((atSec s).val t h)

def Agrees {Q R : Index X I} (a : Family T Q U V) (b : Family T R U V) : Prop :=
  ∀ {x n} (s : X.obj x) (t : (tube I Y).obj n) h k, (a.atSec s).val t h = (b.atSec s).val t k

/-- The nerve inclusion NI|P → NI lifts into all Kan test spaces,
also relative to arbitrary vertical parameters. -/
def Acyclic (I : Thin) (P : I.Obj → Prop) : Prop :=
  ∀ {K Z : Relative.Space} {W : Relative.Terminal.Part Z}, Join.Kan K →
    ∀ g : Join.Label (C := I) P W K, ∃ h : Join.Label (Join.total I) W K, Join.Contains g h

theorem acyclic_id (I : Thin) : Acyclic I (fun _ => True) :=
  fun _ g => ⟨g,fun _ _ _ _ => rfl⟩

/-- Injective extension restricted to diagrams of inclusions of nerves
over a discrete presheaf, with external parameter inclusions. -/
def Injective (T : Pre C) : Prop :=
  ∀ {X : SetPre C} {I : Thin} (Q : Index X I), (∀ {x} (s : X.obj x), Acyclic I (Q.allow s)) →
    ∀ {Y : Simp} {U V : Sub Y}, Pasting.Below U V →
      ∀ a : Family T Q U V, ∃ b : Family T (Index.all X I) U V, Agrees a b

/-- A common vertex in the enlarged space gives an honest extension. -/
def evaluate (b : Family T (Index.all X I) U V) (i : I.Obj) :
    Label (full X) (power T V) where
  val s _ := {
    val := fun t h => (b.atSec s).val (constant _ i,t) ⟨h,.inr (fun _ => trivial)⟩
    natural := fun f t h => (b.atSec s).natural f (constant _ i,t) ⟨h,.inr (fun _ => trivial)⟩ }
  natural f s _ := PartialMap.ext fun t h =>
    b.natural f s (constant _ i,t) ⟨h,.inr (fun _ => trivial)⟩

end WeakUnits.Theta.Descent
