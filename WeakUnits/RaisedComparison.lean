module
public import WeakUnits.ExtensionOfFamilies

@[expose] public section

/-! # Transport of path extension with fixed ends on arbitrary pairs of raised subdomains -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Site.PathRestriction
variable {C D E : Cat} {V : Pre C} {T : Pre D} {R : Pre E}
    {X : SetPre C} {Y : SetPre D} {Z : SetPre E}
    {A B : Part X}

namespace Domains
variable (I : Domains X V Y T)

def atPart (a : Part X) {b : Part Y} (h : I.part a = b) :
    Pasting.SimpIso (space a V) (space b T) :=
  h ▸ I.compare a

theorem commutes {a b : Part Y} (u : I.part A = a) (v : I.part B = b)
    (i : Below A B) (j : Below a b) :
    (select V i).thenMap (I.atPart A u).to =
      (I.atPart B v).to.thenMap (select T j) := by
  subst a
  subst b
  exact I.square i

abbrev total := I.atPart _ I.full

def ends (e : Fin 2 → (space (Site.full X) V).obj 0) (j : Fin 2) :=
  I.total.to.app (e j)

theorem solve {a b : Part Y} (u : I.part A = a) (v : I.part B = b)
    (k : InjectiveFibrant T) (i : Below A B) (j : Below a b)
    (e : Fin 2 → (space (Site.full X) V).obj 0)
    (h : Solves (select V i) (fun t => (select V (top B)).app (e t))) :
    Solves (select T j) (fun t => (select T (top b)).app (I.ends e t)) :=
  Indexed.PathSquare.solve (I.atPart B v) (I.atPart A u) (I.commutes u v i j)
    (fun t => congrArg (fun f => Pasting.Map.app f (e t)) (I.commutes v I.full (top B) (top b)))
    h (select_fib k j)

theorem finish {a : Part Y} (u : I.part A = a)
    (k : InjectiveFibrant T) (e : Fin 2 → (space (Site.full X) V).obj 0)
    (h : Solves (select V (top A)) e) : Solves (select T (top a)) (I.ends e) :=
  Indexed.PathSquare.solve I.total (I.atPart A u) (I.commutes u I.full (top A) (top a))
    (fun _ => rfl) h (select_fib k _)

end Domains

end
end WeakUnits.Theta.Positive.PureSite.Extension
