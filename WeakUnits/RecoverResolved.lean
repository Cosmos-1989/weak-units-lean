module
public import WeakUnits.EvaluatePacked

@[expose] public section

/-! # Recovery of all simplices of a resolved filler from its coherent cone -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}
variable (a : (S.resolved d).obj n)

theorem old_recovered (t : K.obj n) (s : Entry S.domain x n) (h : S.domain.has s.label) :
    (lower (principal a) t).val s.label h = valueAt a t (Arrow.ident _) s := by
  rcases h with h|⟨f,e⟩
  · exact (lower_old _ _ _ h).trans (value_old a t _ s h).symm
  let b := (center S.domain S.globe.src).app (m := n) S.globe.label
  let u := lower (principal a) t
  have d : s = b.pull f := Entry.old_ext e.symm (.inr ⟨f,e⟩)
  exact (u.congr _ (S.domain.stable f (occurs _ _)) e.symm).trans
    ((u.natural f _ (occurs _ _)).trans
      ((congrArg (T.act f).app (lower_base _ _)).trans
        ((value_pull a t (Arrow.ident n) b f).symm.trans
          (congrArg (valueAt a t (Arrow.ident n)) d.symm))))

theorem unpack_value (t : K.obj n) (s : Entry S.domain x n) :
    interpret ((S.unpackResolved d).app a) t s = valueAt a t (Arrow.ident n) s := by
  by_cases h : S.domain.has s.label
  · exact (on_domain _ _ _ h).trans (old_recovered a t s h)
  let p := (s.trace h).post (presentations S.domain s.label).forget
  exact (outside _ _ _ h).trans
    ((value_pull a t (Arrow.ident _) (Entry.display p) (s.trace h).first.2.val).symm.trans
      (congrArg (valueAt a t _) (Entry.recover_display s h)))

theorem pack_unpack :
    (S.packResolved d).app ((S.unpackResolved d).app a) = a := by
  apply Subtype.ext
  apply Map.ext
  rintro m ⟨t,v⟩
  apply Transform.ext
  rintro x k ⟨s,u⟩
  exact (unpack_value ((S.resolved d).act (u.comp v) a) (K.act u t) s).trans
    (congrArg (fun q : ((resolution S.domain).maps T).obj k =>
      (q.val x).app (m := k) (s,Arrow.ident k)) (a.val.natural u (t,v)))

end Stage
end WeakUnits.Theta.Attachment
