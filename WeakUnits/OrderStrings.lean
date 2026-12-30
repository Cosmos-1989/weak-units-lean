module
public import WeakUnits.PuncturedPushout
public import WeakUnits.PaddedObstruction
public import WeakUnits.SegalStringAttachment

@[expose] public section

/-! # Preorder simplices and strings of the associated category -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}
open Bar
open Theta.Attachment (cut)
open Pasting (TrivialFibration SimpIso)
variable (B : Part X) {i j : I.Obj} {T : Pre C}

def asPath (p : Bar.String I.category n) : Simplex I n where
  app i := p.obj i.val (Nat.le_of_lt_succ i.isLt)
  mono := by
    intro i j h
    exact (p.hom i.val j.val h (Nat.le_of_lt_succ j.isLt)).down

def asString (p : Simplex I n) : Bar.String I.category n where
  obj i h := p.app ⟨i,Nat.lt_succ_of_le h⟩
  hom i j a b := ⟨p.mono (x := ⟨i,Nat.lt_succ_of_le (Nat.le_trans a b)⟩)
    (y := ⟨j,Nat.lt_succ_of_le b⟩) a⟩
  unit _ _ := rfl
  comp _ _ _ _ _ _ := rfl

def stringIso (I : Thin) : SimpIso (Join.Nerves.simp I) (Bar.nerve I.category) :=
  ⟨⟨asString,fun _ _ => rfl⟩,⟨asPath,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

abbrev pieces (i : I.Obj) := (cut B (D.label i)).asPre

theorem proper_cut (i : I.Obj) : cut A (D.label i) = S.proper (D.src i) := by
  apply Part.ext
  intro x f
  exact (D.boundary i f).trans (S.proper_iff _).symm

def along (u : I.category.Hom i j) : NatMap (D.pieces B i) (D.pieces B j) where
  app a := ⟨C.mul a.val (D.operator u.down),(congrArg B.has
    ((X.comp _ _ _).symm.trans (congrArg (X.res a.val) (D.value u.down)))).mpr a.property⟩
  natural g a := Subtype.ext (C.assoc g a.val (D.operator u.down))

end
end WeakUnits.Theta.Presentation
