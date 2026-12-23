module
public import WeakUnits.PureTotals
public import WeakUnits.FreeArity

@[expose] public section

/-! # Descent of predicates on nonglobular presentations -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

/-- A property of presentations, unchanged under active positive refinement.
    Lower-direction products already have a value prescribed by the root. -/
structure Marked (N : System S (site n)) where
  root : Root (headLayer N)
  holds : ∀ (P : Profile n), P.large → ∀ {a}, (N.atShape P.shape).X a → Prop
  refine : ∀ {P Q : Profile n} (u : P.large) (v : Q.large)
      (f : (theta n).hom P.shape Q.shape) (p : (site n).has f),
      (Support.thetaSystem n).active f → ∀ {a} (x : (N.atShape Q.shape).X a),
        holds P u ((N.pull f p).val _ x) ↔ holds Q v x
  lower : ∀ {P : Profile n} (u : P.large) {i a b c} (p : S.P i a b c)
      (x : (N.atShape P.shape).X a) (y : (N.atShape P.shape).X b),
    holds P u ((N.atShape P.shape).op p x y) ↔ root.test p (total N P x) (total N P y)

structure Descends (N : System S (site n)) : Prop where
  exists_mark : ∀ M : Marked N, ∃ F : ∀ a, (headLayer N).X a → Prop,
    (∀ {i a b c} (p : S.P i a b c) (x : (headLayer N).X a) (y : (headLayer N).X b),
      F c ((headLayer N).op p x y) ↔ M.root.test p x y) ∧
    (∀ {P : Profile n} (u : P.large) {a} (x : (N.atShape P.shape).X a),
      F _ (total N P x) ↔ M.holds P u x)

/-- A composite is either a product in a lower direction, or the
    total of a nontrivial pure diagram. -/
def Decomposes (N : System S (site n)) (r : Arity (headLayer N)) :=
  ∀ {a} (x : (headLayer N).X a), 1 < r.count x →
    Arity.Split x ∨ ∃ P : Profile n, P.large ∧ ∃ y, total N P y = x

theorem free_descends (S : Signature B d) (G : B → Type) :
    Descends (constant (free S G) (site 0)) where
  exists_mark M := ⟨M.root.descend, M.root.descend_op, fun {_} u => (u trivial).elim⟩

theorem free_decomposes (S : Signature B d) (G : B → Type) :
    Decomposes (constant (free S G) (site 0)) (Arity.freeArity S G) :=
  fun x h => Or.inl (Arity.split x h)

end Native
end
end WeakUnits.Cells
