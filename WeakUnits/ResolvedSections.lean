module
public import WeakUnits.ReadResolved

@[expose] public section

/-! # A lift on each resolved simplex, natural in the test object and simplex -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}
variable (a : (S.resolved d).obj n)

def sectionAt (v : Arrow m n) (s : Entry S.domain x m) :
    (d.atSection s.label).obj m :=
  ⟨⟨fun z => valueAt a z.1 (z.2.comp v) (s.change z.2),
      fun u z => value_natural a z.1 (z.2.comp v) (s.change z.2) u⟩,
    fun t u => ⟨fun h => value_given a t _ _ h,Label.ext fun f h =>
      (value_pull a t (u.comp v) (s.change u) f).symm.trans
        (value_old a t (u.comp v) ((s.change u).pull f) h)⟩⟩

theorem section_pull (v : Arrow m n) (s : Entry S.domain x m)
    (f : C.hom y x) (b : Entry S.domain y m) (e : s.pull f = b) :
    (d.along f (congrArg Entry.label e)).app (sectionAt a v s) = sectionAt a v b := by
  subst b
  exact Subtype.ext (Map.ext fun z => (value_pull a z.1 (z.2.comp v) (s.change z.2) f).symm)

def principal (a : (S.resolved d).obj n) : (S.target d).obj n :=
  sectionAt a (Arrow.ident _) ((center S.domain S.globe.src).app S.globe.label)

theorem principal_constant (p : Bar.String S.punctured m) (v : Arrow m n) :
    ((S.based d).proj p.first).app (sectionAt a v (Entry.display p)) =
      (S.target d).act v (principal a) := by
  let b : Entry S.domain S.globe.src m :=
    (center S.domain S.globe.src).app S.globe.label
  have e : (Entry.display p).pull (S.leg p.first) = b :=
    (Entry.old_ext (s := b) (t := (Entry.display p).pull (S.leg p.first))
      (S.value p.first).symm (occurs _ _)).symm
  exact section_pull a v _ _ b e

end Stage
end WeakUnits.Theta.Attachment
