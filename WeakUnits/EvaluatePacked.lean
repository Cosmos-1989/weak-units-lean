module
public import WeakUnits.ResolvedConeMaps

@[expose] public section

/-! # Evaluation after assembly on the principal globe and on a string -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}
open Problem (read)
variable (a : (S.Coherent d).obj n)

theorem value_pack (t : K.obj m) (v : Arrow m n) (s : Entry S.domain x m) :
    valueAt ((S.packResolved d).app a) t v s =
      interpret ((S.Coherent d).act v a) t s :=
  (congrArg (fun b => interpret b (K.act (Arrow.ident m) t) s)
    ((S.Coherent d).ident ((S.Coherent d).act v a))).trans
      (congrArg (fun u => interpret ((S.Coherent d).act v a) u s) (K.ident t))

theorem read_principal (t : K.obj m) (v : Arrow m n) :
    read (principal ((S.packResolved d).app a)) t v = read a.value t v := by
  let s := (center S.domain S.globe.src).app (m := m) S.globe.label
  exact (value_pack a t v s).trans ((on_domain _ t s (occurs _ _)).trans (lower_base _ _))

theorem value_display (t : K.obj m) (v : Arrow m n) (p : Bar.String S.punctured m) :
    valueAt ((S.packResolved d).app a) t v (Entry.display p) =
      read (a.cone.val p v) t (Arrow.ident _) := by
  let b := (S.Coherent d).act v a
  refine (value_pack a t v _).trans ((outside b t (Entry.display p) p.first.out).trans ?_)
  exact (congrArg (fun f => (T.act f).app (atString b t p))
    (Entry.first_display p p.first.out)).trans (T.ident _)

theorem read_display (p : Bar.String S.punctured m) (v : Arrow m n)
    (t : K.obj k) (u : Arrow k m) :
    read (sectionAt ((S.packResolved d).app a) v (Entry.display p)) t u =
      read (a.cone.val p v) t u := by
  let r := (S.packResolved d).app a
  refine (congrArg (valueAt r t (u.comp v)) (Entry.display_change p u)).trans
    ((value_pull r t (u.comp v) (Entry.display (p.res u)) (p.front u).val).trans ?_)
  exact (congrArg (T.act (p.front u).val).app (value_display a t (u.comp v) (p.res u))).trans
    (congrArg (fun w : (d.atSection p.first.label).obj k => read w t (Arrow.ident k))
      (a.cone.natural u p v).symm)

theorem unpack_pack :
    (S.unpackResolved d).app ((S.packResolved d).app a) = a :=
  Diagram.Base.Section.ext (Subtype.ext (Map.ext fun z => read_principal a z.1 z.2))
    (Cone.ext fun p v => Subtype.ext (Map.ext fun z => read_display a p v z.1 z.2))

end Stage
end WeakUnits.Theta.Attachment
