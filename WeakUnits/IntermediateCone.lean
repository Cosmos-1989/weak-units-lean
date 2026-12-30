module
public import WeakUnits.ReadIntermediate

@[expose] public section

/-! # The coherent cone determined by any intermediate lift -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

variable (a : (choices S d).obj n)

def sectionAt (v : Arrow m n) (s : RelativeEntry B S.domain x m) :
    (d.atSection s.label).obj m :=
  ⟨⟨fun z => valueAt a z.1 (z.2.comp v) (s.change z.2),
      fun u z => value_natural a z.1 (z.2.comp v) (s.change z.2) u⟩,
    fun t u => ⟨fun h => value_given a t _ _ h,Label.ext fun f h =>
      (value_pull a t (u.comp v) (s.change u) f).symm.trans
        (value_old a t (u.comp v) ((s.change u).pull f) h)⟩⟩

theorem section_pull (v : Arrow m n) (s : RelativeEntry B S.domain x m)
    (f : C.hom y x) (b : RelativeEntry B S.domain y m) (e : s.pull f = b) :
    (d.along f (congrArg RelativeEntry.label e)).app (sectionAt a v s) = sectionAt a v b := by
  subst b
  exact Subtype.ext (Map.ext fun z => (value_pull a z.1 (z.2.comp v) (s.change z.2) f).symm)

def unpack (S : Stage B) (d : Problem B T U) :
    Map (choices S d) (S.family d).limit where
  app a :=
    { val := fun p v => sectionAt a v (RelativeEntry.display B p)
      natural := fun u p v =>
        (section_pull a (u.comp v) (RelativeEntry.display B (p.res u)) (p.front u).val
          ((RelativeEntry.display B p).change u) (RelativeEntry.display_change B p u).symm).symm }
  natural _ _ := rfl

theorem solution_cone (S : Stage B) (d : Problem B T U) :
    (fromSolution S d).thenMap (unpack S d) = S.cone d := by
  apply Map.ext
  intro n a
  apply Cone.ext
  intro m p v
  apply Subtype.ext
  apply Map.ext
  intro k z
  exact (T.obj _).ident _

end Stage.Intermediate

end WeakUnits.Theta.Attachment
