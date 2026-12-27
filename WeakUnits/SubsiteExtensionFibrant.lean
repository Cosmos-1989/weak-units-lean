module
public import WeakUnits.SiteExtension
public import WeakUnits.ProbeFibration

@[expose] public section

/-! # Compatible families on a full subsite preserve injective fibrancy -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Subsite
variable {C : Cat} {W : Wide C} {P : Space W}

variable {S : Subsite W} {Y : Space S.arrows}

def induce (a : Mor (P.pull S.root) Y) : Mor P (extend Y) where
  val _ :=
    { app t :=
        { val s := (a.val s.src).app ((P.act s.arrow s.pos).app t)
          compat := fun {u v} f => (a.natural f.leg f.mem _).symm.trans
            (congrArg (a.val u.src).app ((P.comp _ v.arrow _ v.pos t).trans
              (Probes.action_eq P _ u.pos f.comm t))) }
      natural u t := Family.ext Y fun s => (congrArg (a.val s.src).app
        ((P.act s.arrow s.pos).natural u t)).trans ((a.val s.src).natural u _) }
  natural f h t := Family.ext Y fun s => congrArg (a.val s.src).app
    (P.comp s.arrow f s.pos h t)

def extract (g : Mor P (extend Y)) := (g.pull S.root).seq (evaluate Y)

theorem extract_induce (a : Mor (P.pull S.root) Y) : extract (induce a) = a :=
  Mor.ext fun x _ t => congrArg (a.val x).app (P.ident t)

theorem induce_extract (g : Mor P (extend Y)) : induce (extract g) = g := by
  apply Mor.ext
  intro x n t
  apply Family.ext
  intro s
  refine (congrArg ((evaluate Y).val s.src).app (g.natural s.arrow s.pos t)).trans ?_
  have eq (f : C.hom s.src.val x) (h : W.has f) (w : f = s.arrow) :
      ((g.val x).app t).val ⟨s.src,f,h⟩ = ((g.val x).app t).val s := by subst f; rfl
  exact eq _ _ (C.left _)

theorem extract_injective {g l : Mor P (extend Y)} (e : extract g = extract l) : g = l :=
  (induce_extract g).symm.trans ((congrArg induce e).trans (induce_extract l))

theorem extend_fibrant (k : Fibrant Y) : Fibrant (extend Y) := by
  intro P Q f i v g
  obtain ⟨a,h⟩ := k (f.pull S.root) (fun s => i s.val) (fun s => v s.val) (extract g)
  refine ⟨induce a,extract_injective ?_⟩
  change (f.pull S.root).seq (extract (induce a)) = extract g
  rw [extract_induce,h]

end Subsite
end
end WeakUnits.Theta.Positive
