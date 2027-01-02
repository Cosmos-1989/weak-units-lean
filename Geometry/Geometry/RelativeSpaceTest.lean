module
public import Geometry.DiagramPrismFilling
public import Geometry.Realization
public import WeakUnits.Relative
public import WeakUnits.NaturalExtension
public import WeakUnits.BoundaryLifting
@[expose] public section

namespace WeakUnits.Geometry.RelativeTest
attribute [local instance 1500] CategoryTheory.CategoryStruct.toQuiver
open CategoryTheory Theta Theta.Indexed Pasting.Fillers
open Pasting (Simp Arrow PartialMap Sub)
open Relative (Op Tower Family)
noncomputable section

/-- The two ordinal presentations have the same simplicial operators. -/
def ordinal {m n} (v : Arrow m n) : Op m n where
  app i := ⟨v.atV i.val (Nat.le_of_lt_succ i.isLt),
    Nat.lt_succ_of_le (v.bound _ _)⟩
  mono {_ _} h := v.mono _ _ _ _ h

def run (D : Relative.Space) : Simp where
  obj := D.obj
  act v := D.pull (ordinal v)
  ident _ := D.unit _
  comp a b _ := D.comp (ordinal a) (ordinal b) _

/-- All parameters extend, including the empty parameter. -/
def CompleteFibre (Z : Simp) : Prop :=
  Nonempty (Z.obj 0) ∧
  (∀ {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ diagram Z),
      ∃ g : B ⟶ diagram Z, i ≫ g = f) ∧
  ContractibleSpace (space Z)

/-- A presentation of the strict fibre by well-founded attachment data.
Only local lifting and substitutions are needed. -/
def Presentation (Z : Simp) : Prop :=
  ∃ (W : Type) (I : Relative.Order W) (T : Tower I)
    (A B : Family I) (incl : ∀ w, A.has w → B.has w) (x : T.Section A 0),
    Nonempty T.Substitutions ∧ (∀ w, T.EdgeLift w) ∧ (∀ w, T.PositiveLift w) ∧
    ∃ (i : Pasting.Map Z (run (T.fibre incl x)))
      (r : Pasting.Map (run (T.fibre incl x)) Z),
        ∀ {n} (a : Z.obj n), r.app (i.app a) = a

variable {W : Type} {I : Relative.Order W} {J : Ordinary.Category.{0,0}}
  {C : Theta.Cat} {L M : Source J C} {T : Target J C} {K : Simp} {U : Sub K}

private def toArrow {m n} (v : Op m n) : Arrow m n where
  atV i h := (v.app ⟨i,Nat.lt_succ_of_le h⟩).val
  bound i h := Nat.le_of_lt_succ (v.app ⟨i,Nat.lt_succ_of_le h⟩).isLt
  mono i j hi hj h := v.mono (show (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (m+1)) ≤
    ⟨j,Nat.lt_succ_of_le hj⟩ from h)

private theorem missing {m n} {v : Op m n} (d : Relative.Proper v) :
    (Pasting.Skeleta.boundary n).has (toArrow v) := by
  obtain ⟨a,h⟩ := d
  rintro ⟨s,k⟩
  apply h ((ordinal s).app a)
  exact Fin.ext (congrArg (fun q : Arrow n n => q.atV a.val (Nat.le_of_lt_succ a.isLt)) k)

private theorem all_lifts {D : Relative.Space} (h : Relative.Acyclic D) : Acyclic (run D) := by
  apply Pasting.Fillers.of_trivial
  apply Pasting.Skeleta.trivial_iff.mpr
  intro n a b _
  let z : Relative.Boundary D n := {
    atFace := fun v d => a.val (toArrow v) (missing d)
    natural := fun v d w => (a.natural (toArrow w) (toArrow v) (missing d)).symm }
  obtain ⟨x,xh⟩ := h n z
  refine ⟨⟨fun v _ => D.pull (ordinal v) x,fun u v _ => (D.comp (ordinal u) (ordinal v) x).symm⟩,
    Pasting.PartialMap.ext fun v d => ?_, Pasting.PartialMap.ext fun _ _ => rfl⟩
  obtain ⟨j,hj,miss⟩ := Pasting.Skeleta.misses d
  exact xh (ordinal v) ⟨⟨j,Nat.lt_succ_of_le hj⟩,fun i hi =>
    miss i.val (Nat.le_of_lt_succ i.isLt) (congrArg Fin.val hi)⟩

private theorem complete {Z : Simp} (h : Acyclic Z) : CompleteFibre Z :=
  ⟨h.point,Sites.Diagrams.Families.fills_of_iso Z (Iso.refl _) h,acyclic_space h⟩

private theorem lifts {Z : Simp} (h : Presentation Z) : Acyclic Z := by
  obtain ⟨W,I,D,A,B,v,x,⟨s⟩,e,p,i,r,u⟩ := h
  exact Acyclic.retract (all_lifts (D.fixed ((D.simultaneous s e p).2 A B v) x)) i r u

/-- The realized section spaces and all relative fibres of the same tower.
The chosen path on the smaller family is held fixed in all degrees. -/
theorem relative_space (D : Tower I) (s : D.Substitutions)
    (edge : ∀ w, D.EdgeLift w) (pos : ∀ w, D.PositiveLift w) :
    (∀ A : Family I, CompleteFibre (run (D.solutions A))) ∧
    (∀ A B : Family I, ∀ (incl : ∀ w, A.has w → B.has w) (x : D.Section A 0),
      CompleteFibre (run (D.fibre incl x))) := by
  have b := D.simultaneous s edge pos
  exact ⟨fun A => complete (all_lifts (b.1 A)),
    fun A B v x => complete (all_lifts (D.fixed (b.2 A B v) x))⟩

/-- Natural lifts of a prescribed square. Taking K to be the interval
and U its boundary fixes both endpoints. No arrowwise contractibility
assumption is used. -/
theorem natural_space (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T)) (h : Retractable T)
    (e : top.post (project i T) = base.restr (inc U))
    (p : ∀ {a b} (j : J.Hom a b), Presentation (fibre (along (i.val b) (T.obj a))
      (top.post (cross M T j)) (base.post (cross L T j)))) :
    (∃ q : PartialMap (Pasting.full K) (maps M T),
      q.restr (inc U) = top ∧ q.post (project i T) = base) ∧
    Extensible (project i T) top base ∧ CompleteFibre (fibre (project i T) top base) := by
  obtain ⟨q,w,u⟩ := natural_extension i top base h e (fun j => lifts (p j))
  exact ⟨q,w,complete u⟩

end
end WeakUnits.Geometry.RelativeTest
