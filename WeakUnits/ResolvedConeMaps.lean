module
public import WeakUnits.ResolvedSections

@[expose] public section

/-! # The maps between coherent cones and fillers on the relative replacement -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}
variable (S : Stage B) (d : Problem B T U)

def unpackResolved : Map (S.resolved d) (S.Coherent d) where
  app a :=
    { value := principal a
      cone := {
        val := fun p v => sectionAt a v (Entry.display p)
        natural := fun u p v =>
          (section_pull a (u.comp v) (Entry.display (p.res u)) (p.front u).val
            ((Entry.display p).change u) (Entry.display_change p u).symm).symm }
      constant := principal_constant a }
  natural _ _ := rfl

noncomputable def packResolved : Map (S.Coherent d) (S.resolved d) where
  app a :=
    ⟨⟨fun z => (S.assemble d).app ((S.Coherent d).act z.2 a,z.1),by
      intro i j f z
      exact (congrArg (fun t => (S.assemble d).app (t,K.act f z.1))
        ((S.Coherent d).comp f z.2 a).symm).trans
          ((S.assemble d).natural f ((S.Coherent d).act z.2 a,z.1))⟩,
      fun t _ => ⟨assemble_given _ t,assemble_base _ t⟩⟩
  natural u a := Subtype.ext (Map.ext fun z =>
    congrArg (fun t => (S.assemble d).app (t,z.1)) ((S.Coherent d).comp z.2 u a))

theorem pack_compare :
    (S.compare d).thenMap (S.packResolved d) = S.replaceSolutions d := by
  apply Map.ext
  intro n a
  apply Subtype.ext
  apply Map.ext
  rintro m ⟨t,v⟩
  exact assemble_solution (S := S) (d.solutions.act v a) t

end Stage
end WeakUnits.Theta.Attachment
