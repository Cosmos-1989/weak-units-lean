module
public import WeakUnits.OuterIso

@[expose] public section

/-! # Reading the object and arrow presheaves back from an enriched nerve -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

open Interval Interval.Enriched
variable (A : Enriched C)

def objectPanel (b : A.Obj) : A.Panel (pt C) where
  obj _ _ := b
  col i := Fin.elim0 i
  src i := Fin.elim0 i
  dst i := Fin.elim0 i

def objectAt (q : A.Panel (pt C)) := q.obj 0 (Nat.zero_le _)

theorem object_one : Function.Injective (objectAt A) := by
  intro p q h
  refine Panel.ext ?_ (fun i => Fin.elim0 i)
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h

def arrowPanel (a : A.hom.obj x) : A.Panel (susp x) where
  obj i _ := if i = 0 then A.src a else A.dst a
  col _ := a
  src i := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  dst _ := rfl

def arrowAt (p : A.Panel (susp x)) := p.col (0 : Fin 1)

theorem arrow_one : Function.Injective (arrowAt A (x := x)) := by
  intro p q e
  let i := (0 : Fin 1)
  refine Panel.ext ?_ ?_
  · intro j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ 1 from hj) with rfl|k
    · exact (p.dst i).symm.trans ((congrArg A.dst e).trans (q.dst i))
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k)
    exact (p.src i).symm.trans ((congrArg A.src e).trans (q.src i))
  intro j
  obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
  exact e

theorem at_node (p : A.Panel X) (j hj) : objectAt A (p.res (vertex X j hj)) = p.obj j hj := rfl

theorem at_src (p : A.Panel (susp x)) :
    objectAt A (p.res (source x)) = A.src (arrowAt A p) := (p.src (0 : Fin 1)).symm

theorem at_dst (p : A.Panel (susp x)) :
    objectAt A (p.res (target x)) = A.dst (arrowAt A p) := (p.dst (0 : Fin 1)).symm

theorem at_edge (q : A.Panel X) (j : Fin X.len) (f : C.hom x (X.slot j)) :
    arrowAt A (q.res (edge j f)) = A.hom.res f (q.col j) := by
  let i := (0 : Fin 1)
  change (q.along (A.pick (edge j f) i)).edge j = _
  exact (q.edge _ j).trans (congrArg (fun g => A.hom.res g (q.col j))
    (A.picked (edge j f) (hit_edge j f)))

theorem at_column (p : A.Panel X) (j : Fin X.len) :
    arrowAt A (p.res (column X j)) = p.col j := (at_edge _ _ _ _).trans (A.hom.ident _)

theorem at_up (p : A.Panel (susp y)) (f : C.hom x y) :
    arrowAt A (p.res (up f)) = A.hom.res f (arrowAt A p) := by
  rw [← single]
  exact at_edge A p (0 : Fin 1) f

noncomputable def arrowIso : SetIso (homs A.nerve) A.hom where
  to := ⟨arrowAt A,fun f p => at_up _ p f⟩
  inv :=
    { app := arrowPanel A
      natural := fun f a => arrow_one A (at_up A (arrowPanel A a) f).symm }
  left _ := arrow_one A rfl
  right _ := rfl

def assemble (p : Strip A.nerve X) : A.Panel X where
  obj i hi := objectAt A (p.obj i hi)
  col i := arrowAt A (p.col i)
  src i := (at_src A _).symm.trans (congrArg (objectAt A) (p.left i))
  dst i := (at_dst A _).symm.trans (congrArg (objectAt A) (p.right i))

theorem nerve_spine : Spine A.nerve := by
  intro X p
  refine ⟨assemble A p,Strip.ext (fun _ _ => object_one A rfl)
    (fun j => arrow_one A (at_column A _ j)),?_⟩
  intro t h
  subst p
  exact Panel.ext (fun _ _ => rfl) (fun j => (at_column A t j).symm)

theorem nerve_strict (c : ConstantOn S) (k : StrictSegal S A.hom) :
    StrictSegal (Support.wreathSystem S) A.nerve :=
  from_spine c (nerve_spine A) (fun z => (k z).transfer (arrowIso A).symm)

end WeakUnits.Theta.Strings
