module
public import WeakUnits.PrincipalBoundary

@[expose] public section

/-! # Fibrancy of the projection to the common principal path space -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

open Pasting.Fillers (wall attach inc of_full extendMap extend_old)
open Pasting (val_eq Sub)

variable {i : S.punctured.Obj} {q : Map L (S.target d)}
    {s : PartialMap (Pasting.full (times L K)) (T.obj i.src)}
    (e : s.post (evaluate T (cut S.domain i.label)) = expanded i q)

include e in
theorem over_old (t : (times L K).obj n) :
    (evaluate T (cut B i.label)).app (s.val t trivial) = (d.rim i.label).val t.2 trivial :=
  Label.ext fun f h => (Label.at_eq (val_eq e t trivial) f (S.old _ h)).trans
    (lower_old (q.app t.1) t.2 (P.res f i.label) h)

include e in
theorem over_globe (t : L.obj n) (v : K.obj n) :
    (T.act (S.leg i)).app (s.val (t,v) trivial) = read (q.app t) v (Arrow.ident _) := by
  have u := occurs B S.globe.label
  have h : S.domain.has (P.res (S.leg i) i.label) :=
    (congrArg S.domain.has (S.value i)).mpr u
  exact (Label.at_eq (val_eq e (t,v) trivial) (S.leg i) h).trans
    (((lower (q.app t) v).congr h u (S.value i)).trans (lower_base _ _))

theorem projection_kan (S : Stage B) (d : Problem B T U)
    (k : InjectiveFibrant T) (i : S.punctured.Obj) :
    KanFibration ((S.based d).proj i) := by
  apply of_full
  intro L W v a q h
  obtain ⟨s,w,r⟩ := evaluate_fib k _ (inc (wall W U))
    (Pasting.Boxes.total (Pasting.Boxes.left v U)) _ _ (expanded_square i q a h)
  have j {n} (t : L.obj n) (u : K.obj n) g : s.val (t,u) trivial = (d.start i.label).val u g :=
    (val_eq w (t,u) (.inr g)).trans
      ((Pasting.Fillers.fixed (d.square i.label) a).1 t u g)
  refine ⟨extendMap s j (over_old r),extend_old j (over_old r) w,?_⟩
  intro n t
  apply Subtype.ext
  apply Map.ext
  rintro m ⟨u,p⟩
  exact (over_globe r (L.act p t) u).trans
    (congrArg (fun y => read y u (Arrow.ident m)) (q.natural p t))

theorem target_kan (S : Stage B) (d : Problem B T U) (k : InjectiveFibrant T) :
    KanObject (S.target d) :=
  Pasting.Fillers.kan (d.square _) (evaluate_fib k _)

end Stage

end WeakUnits.Theta.Attachment
