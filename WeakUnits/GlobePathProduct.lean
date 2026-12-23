module
public import WeakUnits.GlobeAttachment
public import WeakUnits.PathAdjustment
public import WeakUnits.ProductComponents

@[expose] public section

/-! # The exact product of path spaces for a family of generating globes -/
namespace WeakUnits.Theta.Site
open Pasting (Simp Map Sub PartialMap Arrow KanFibration)
variable {C : Cat} {P : SetPre C} {A B : Part P} {z : C.Obj} {U : Part (yo z)} {I : Type}
  {Y : Pre C} {m n k : Nat}

namespace Globes
variable (D : Globes A B U I)
open Pasting.Arc (atEnd across border)
open Pasting.Families (pi)
variable (e : Fin 2 → (space B Y).obj 0) (g : (space A Y).obj 1)

abbrev cellEnds (i : I) (j : Fin 2) := (slot D Y i).app (e j)
abbrev locals (i : I) :=
  Indexed.Extensions (evaluate Y U) (cellEnds D e i) ((rim D Y i).app g)
abbrev paths := Indexed.Extensions (select Y D.old) e g

def split : Map (paths D e g) (pi (locals D e g)) where
  app s i := (PathRestriction.translate (slot D Y i) (rim D Y i)
    (fun t => square D t i) e g).app s
  natural _ _ := rfl

theorem assemble (s : (pi (locals D e g)).obj n) (u : Arrow m 1) (v : Arrow m n) :
    ∃ t : (space B Y).obj m, (select Y D.old).app t = (space A Y).act u g ∧
      ∀ i, (slot D Y i).app t = (s i).val.app (u,v) :=
  join D _ _ (fun i => ((s i).property u v).2)

variable (sides : ∀ j, (select Y D.old).app (e j) = atEnd g j)

noncomputable def paste : Map (pi (locals D e g)) (paths D e g) where
  app s := ⟨{
    app := fun z => (assemble D e g s z.1 z.2).choose
    natural := by
      rintro m n t ⟨u,v⟩
      apply ext D
      · exact (assemble D e g s (t.comp u) (t.comp v)).choose_spec.1.trans
          (((space A Y).comp t u g).symm.trans
            (congrArg ((space A Y).act t) (assemble D e g s u v).choose_spec.1.symm))
      exact fun i => ((assemble D e g s (t.comp u) (t.comp v)).choose_spec.2 i).trans
        (((s i).val.natural t (u,v)).trans (congrArg ((Y.obj z).act t)
          ((assemble D e g s u v).choose_spec.2 i).symm)) },
    by
      intro m u v
      have a := (assemble D e g s u v).choose_spec
      refine ⟨?_,a.1⟩
      intro h
      let b := (border e).val u h
      have eq (i) : (slot D Y i).app b = (s i).val.app (u,v) :=
        (Pasting.val_eq (Indexed.endpoints (slot D Y i) e) u h).trans
          (((s i).property u v).1 h).symm
      apply ext D
      · exact a.1.trans (Pasting.val_eq (Pasting.Arc.over _ _ _ sides) u h).symm
      exact fun i => (a.2 i).trans (eq i).symm⟩
  natural _ _ := rfl

noncomputable def decomposition : Pasting.SimpIso (paths D e g) (pi (locals D e g)) where
  to := split D e g
  inv := paste D e g sides
  left := by
    intro n t
    apply Subtype.ext
    apply Map.ext
    rintro m ⟨u,v⟩
    have a := (assemble D e g ((split D e g).app t) u v).choose_spec
    exact ext D (a.1.trans (t.property u v).2.symm) a.2
  right := by
    intro n t
    funext i
    apply Subtype.ext
    apply Map.ext
    exact fun z => (assemble D e g t z.1 z.2).choose_spec.2 i

include sides
theorem coordinates (k : InjectiveFibrant Y) {x y : (paths D e g).obj 0}
    (c : ∀ i, (locals D e g i).cls ((split D e g).app x i) =
        (locals D e g i).cls ((split D e g).app y i)) :
    (paths D e g).cls x = (paths D e g).cls y := by
  have fib (i) : Pasting.KanObject (locals D e g i) :=
    Pasting.Fillers.kan (Pasting.Arc.over (evaluate Y U) (cellEnds D e i)
      ((rim D Y i).app g) (fun j =>
      (square D (e j) i).trans (congrArg (rim D Y i).app (sides j)))) (evaluate_fib k _)
  let F := decomposition D e g sides
  have h := Pasting.Families.equal fib (x := F.to.app x) (y := F.to.app y) c
  exact (congrArg (paths D e g).cls (F.left x).symm).trans
    ((congrArg F.inv.components h).trans (congrArg (paths D e g).cls (F.left y)))

end Globes
end WeakUnits.Theta.Site
