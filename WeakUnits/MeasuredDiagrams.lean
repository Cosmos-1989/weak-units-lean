module
public import WeakUnits.ColumnArity

@[expose] public section

/-! # Detecting proper support by the number of top-dimensional generators -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

variable {P Q : Profile n} {N : System S (site n)}

/-- Restricting to part of the diagram strictly lowers the arity. It suffices
    to test arrows from the top globe, by uniqueness of the principal image. -/
def Measured (N : System S (site n)) (r : Arity (headLayer N)) :=
  ∀ {P : Profile n} (f : (theta n).hom (topGlobe n).obj P.shape) (p : (site n).has f)
    {a} (s : (N.atShape P.shape).X a), ¬ (Support.thetaSystem n).active f →
    r.count ((N.pull f p).val _ s) < r.count (total N P s)

def Nontrivial (N : System S (site n)) (r : Arity (headLayer N)) :=
  ∀ {P : Profile n}, P.large → ∀ {a} (s : (N.atShape P.shape).X a), 1 < r.count (total N P s)

variable {r : Arity (headLayer N)}

theorem Measured.smaller (v : Measured N r) (f : (theta n).hom P.shape Q.shape)
    (p : (site n).has f) (k : ¬ (Support.thetaSystem n).active f)
    (s : (N.atShape Q.shape).X a) :
    r.count (total N P ((N.pull f p).val _ s)) < r.count (total N Q s) := by
  have e : total N P ((N.pull f p).val _ s) =
      (N.pull _ ((site n).comp P.pos p)).val a s := N.comp _ _ P.pos p s
  rw [e]
  apply v (P := Q) _ _ s
  intro w
  apply k
  have u := ((Support.thetaSystem n).active_iff _).mp w
  rw [((Support.thetaSystem n).pre_active P.active f).1] at u
  exact ((Support.thetaSystem n).active_iff _).mpr u

theorem Measured.bound (v : Measured N r)
    (f : (theta n).hom (topGlobe n).obj P.shape) (p : (site n).has f)
    (s : (N.atShape P.shape).X a) :
    r.count ((N.pull f p).val _ s) ≤ r.count (total N P s) ∧
      (r.count ((N.pull f p).val _ s) = r.count (total N P s) → (Support.thetaSystem n).active f) := by
  by_cases w : (Support.thetaSystem n).active f
  · exact ⟨Nat.le_of_eq (congrArg r.count (total_of_active f p w s)),fun _ => w⟩
  have l := v f p s w
  exact ⟨Nat.le_of_lt l,fun t => (Nat.ne_of_lt l t).elim⟩

theorem constant_measured (A : Layer S) (r : Arity A) :
    Measured (constant A (site 0)) r := fun {_} _ _ {_} _ z => (z trivial).elim

theorem constant_nontrivial (A : Layer S) (r : Arity A) :
    Nontrivial (constant A (site 0)) r := fun u => (u trivial).elim

end Native
end
end WeakUnits.Cells
