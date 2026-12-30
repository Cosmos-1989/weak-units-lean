module
public import WeakUnits.IntermediateAssembly
public import WeakUnits.IntermediateCone

@[expose] public section

/-! # Reading the assembled lift recovers every simplex of its coherent cone -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

noncomputable def pack (S : Stage B) (d : Problem B T U) : Map (S.family d).limit (choices S d) where
  app a :=
    ⟨⟨fun z => (assemble S d).app ((S.family d).limit.act z.2 a,z.1),by
      intro i j f z
      exact (congrArg (fun t => (assemble S d).app (t,K.act f z.1))
        ((S.family d).limit.comp f z.2 a).symm).trans
          ((assemble S d).natural f ((S.family d).limit.act z.2 a,z.1))⟩,
      fun t _ => ⟨assemble_given _ t,assemble_base _ t⟩⟩
  natural u a := Subtype.ext (Map.ext fun z =>
    congrArg (fun t => (assemble S d).app (t,z.1)) ((S.family d).limit.comp z.2 u a))

variable (a : (S.family d).limit.obj n)

theorem value_pack (t : K.obj m) (v : Arrow m n) (s : RelativeEntry B S.domain x m) :
    valueAt ((pack S d).app a) t v s =
      interpret ((S.family d).limit.act v a) t s :=
  (congrArg (fun b => interpret b (K.act (Arrow.ident m) t) s)
    ((S.family d).limit.ident ((S.family d).limit.act v a))).trans
      (congrArg (fun u => interpret ((S.family d).limit.act v a) u s) (K.ident t))

theorem value_display (t : K.obj m) (v : Arrow m n) (p : Bar.String S.punctured m) :
    valueAt ((pack S d).app a) t v (RelativeEntry.display B p) =
      read (a.val p v) t (Arrow.ident _) := by
  let b := (S.family d).limit.act v a
  refine (value_pack a t v _).trans ((outside b t (RelativeEntry.display B p) (fun h => p.first.out (S.old _ h))).trans ?_)
  exact (congrArg (fun f => (T.act f).app (atString b t p))
    (RelativeEntry.first_display B p (fun h => p.first.out (S.old _ h)))).trans (T.ident _)

theorem read_display (p : Bar.String S.punctured m) (v : Arrow m n)
    (t : K.obj k) (u : Arrow k m) :
    read (sectionAt ((pack S d).app a) v (RelativeEntry.display B p)) t u =
      read (a.val p v) t u := by
  let r := (pack S d).app a
  refine (congrArg (valueAt r t (u.comp v)) (RelativeEntry.display_change B p u)).trans
    ((value_pull r t (u.comp v) (RelativeEntry.display B (p.res u)) (p.front u).val).trans ?_)
  exact (congrArg (T.act (p.front u).val).app (value_display a t (u.comp v) (p.res u))).trans
    (congrArg (fun w : (d.atSection p.first.label).obj k => read w t (Arrow.ident k))
      (a.natural u p v).symm)

theorem unpack_pack : (unpack S d).app ((pack S d).app a) = a :=
  Cone.ext fun p v => Subtype.ext (Map.ext fun z => read_display a p v z.1 z.2)

end Stage.Intermediate

end WeakUnits.Theta.Attachment
