module
public import WeakUnits.BasedLimit
public import WeakUnits.PointwiseCones
public import WeakUnits.CartesianLimit

@[expose] public section

/-! # Sections of a coherent family over a constant base and their fibres -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

namespace Base
open Pasting.Arc (fibre)
variable (A : Base P Z)

abbrev fixedBase (J : Category.{0,0}) (Z : Simp) := Points.constant J Z

def uniform (J : Category.{0,0}) (Z : Simp) : Map Z (fixedBase J Z).limit where
  app t := ⟨fun _ u => Z.act u t,fun v _ u => Z.comp v u t⟩
  natural u t := Cone.ext fun _ v => Z.comp v u t

def projMap : NatMap P (fixedBase J Z) := ⟨A.proj,fun f t => A.fixed f t⟩

def asPullback : SimpIso A.limit.space (Fork.obj A.projMap.onLimit (uniform J Z)) where
  to := Fork.pair A.underlying A.limit.proj (fun t => Cone.ext fun p v => t.constant p v)
  inv :=
    { app := fun t => ⟨t.snd,t.fst,fun p v =>
        congrArg (fun z : Cone (fixedBase J Z) (simplex _) => (show Z.obj _ from z.val p v)) t.meet⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

theorem kan (l : ∀ j, KanFibration (A.proj j)) : KanFibration A.limit.proj :=
  NatMap.kan_seq (TrivialFibration.kan A.asPullback.trivial)
    (MappingPath.right_kan (q := uniform J Z) (A.projMap.kan l))

def atPoint (z : Z.obj 0) : Diagram J where
  obj j := (fibre (A.proj j) z).toSimp
  res f :=
    { app := fun t => ⟨(P.res f).app t.val,(A.fixed f t.val).trans t.property⟩
      natural := fun u t => Subtype.ext ((P.res f).natural u t.val) }
  unit _ := Subtype.ext (P.unit _)
  comp f g _ := Subtype.ext (P.comp f g _)

def fibreLimit (z : Z.obj 0) :
    SimpIso (fibre A.limit.proj z).toSimp (A.atPoint z).limit where
  to :=
    { app := fun t =>
        { val := fun p u => ⟨t.val.cone.val p u,(t.val.constant p u).trans
            ((congrArg (Z.act u) t.property).trans (Z.constant_natural z u))⟩
          natural := fun u p v => Subtype.ext (t.val.cone.natural u p v) }
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t => ⟨⟨Z.constant z _,
        ⟨fun p u => (t.val p u).val,fun u p v => congrArg Subtype.val (t.natural u p v)⟩,
        fun p u => (t.val p u).property.trans (Z.constant_natural z u).symm⟩,rfl⟩
      natural := fun u _ => Subtype.ext (Section.ext (Z.constant_natural z u).symm rfl) }
  left t := Subtype.ext (Section.ext t.property.symm rfl)
  right _ := rfl

end Base
end Diagram
end WeakUnits.Bar
