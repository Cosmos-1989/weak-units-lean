module
public import WeakUnits.Descent

@[expose] public section

/-! # Two coordinate descriptions of simplicial sets

Passing between finite monotone functions and endpoint-bounded ordinal
maps is inverse in every degree, including degree zero. No subdivision
or fibrant replacement is involved.
-/
namespace WeakUnits.Pasting
open Theta.Descent
variable {k m n : Nat} {X Y : Simp}

def Arrow.fromOp (a : Relative.Op m n) : Arrow m n where
  atV i hi := (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).val
  bound i hi := Nat.le_of_lt_succ (a.app ⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)).isLt
  mono _ _ _ _ h := a.mono h

theorem Arrow.from_ordinal (f : Arrow m n) : fromOp (ordinalOp f) = f := rfl
theorem Arrow.to_ordinal (a : Relative.Op m n) : ordinalOp (fromOp a) = a := rfl

def Simp.asSpace (X : Simp) : Relative.Space where
  obj := X.obj
  pull a := X.act (Arrow.fromOp a)
  unit := X.ident
  comp a b t := X.comp (Arrow.fromOp a) (Arrow.fromOp b) t

def Sub.asPart (V : Sub X) : Relative.Terminal.Part X.asSpace where
  holds := V.has
  stable a _ h := V.stable (Arrow.fromOp a) h

def Sub.space (V : Sub X) : Relative.Space where
  obj n := {t : X.obj n // V.has t}
  pull a t := ⟨_,V.stable (Arrow.fromOp a) t.property⟩
  unit t := Subtype.ext (X.ident t.val)
  comp a b t := Subtype.ext (X.comp (Arrow.fromOp a) (Arrow.fromOp b) t.val)

def Map.range (f : Map X Y) : Sub Y where
  has t := ∃ s, f.app s = t
  stable := by
    rintro _ _ a _ ⟨s,rfl⟩
    exact ⟨_,f.natural a s⟩

def Arrow.time (t : CutMaps.Nerve.Simplex CutMaps.Nerve.interval n) : Arrow n 1 where
  atV i hi := if (show Bool from t.app ⟨i,Nat.lt_succ_of_le hi⟩) = true then 1 else 0
  bound _ _ := by split <;> decide
  mono i j hi hj h := by
    have e := t.mono (x := (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (n+1)))
      (y := (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1))) h
    split
    · rename_i a
      rw [ite_eq_left (e a)]
      exact Nat.le_refl _
    exact Nat.zero_le _

theorem Arrow.time_natural (a : Relative.Op m n) (t : CutMaps.Nerve.Simplex CutMaps.Nerve.interval n) :
    time (CutMaps.thenMap a t) = (fromOp a).comp (time t) := rfl

theorem Arrow.time_false (n) : time (Relative.Terminal.endpoint n false) = Cylinder.const 0 n := rfl
theorem Arrow.time_true (n) : time (Relative.Terminal.endpoint n true) = Cylinder.const 1 n := rfl

end WeakUnits.Pasting

namespace WeakUnits.Relative
def Space.asSimp (K : Space) : Pasting.Simp where
  obj := K.obj
  act f := K.pull (Theta.Descent.ordinalOp f)
  ident := K.unit
  comp a b t := K.comp (Theta.Descent.ordinalOp a) (Theta.Descent.ordinalOp b) t

theorem Space.round (K : Space) : K.asSimp.asSpace = K := rfl
end WeakUnits.Relative

namespace WeakUnits.Pasting
theorem Simp.round (X : Simp) : X.asSpace.asSimp = X := rfl
end WeakUnits.Pasting
