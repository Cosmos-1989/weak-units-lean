module
public import WeakUnits.NontrivialDisplays
public import WeakUnits.FreePresentations

@[expose] public section

/-! # Binary cuts while passing through the layers of a pure shape -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

def Common (E : T → T → Type) (x y : T) : Prop :=
  ∃ z, Nonempty (E x z) ∧ Nonempty (E y z)

theorem Common.symm {x y : T} (u : Common E x y) : Common E y x := by
  obtain ⟨z,f,g⟩ := u
  exact ⟨z,g,f⟩

/-- At an intermediate dimension, a binary cut is either in the
remaining shape or in the operations on its labels. -/
structure Frame (N : System S (site n)) (E : T → T → Type) where
  chain : ∀ {x y z}, E x y → E y z → E x z
  read : T → Sigma (headLayer N).X
  same : ∀ {x y}, E x y → read x = read y
  point : Cut (headLayer N) → T
  binary : ∀ c, read (point c) = c.total
  joint : ∀ {v w}, Move v w → Common E (point v) (point w)
  draw : ∀ (P : Profile n), P.large → ∀ {a}, (N.atShape P.shape).X a → T
  value : ∀ (P : Profile n) (k : P.large) {a} (x : (N.atShape P.shape).X a),
    read (draw P k x) = ⟨a,total N P x⟩
  refine : ∀ {P Q : Profile n} (u : P.large) (v : Q.large)
      (f : (theta n).hom P.shape Q.shape) (p : (site n).has f),
      (Support.thetaSystem n).active f → ∀ {a} (x : (N.atShape Q.shape).X a),
        E (draw P u ((N.pull f p).val _ x)) (draw Q v x)
  lower : ∀ {P : Profile n} (u : P.large) {i a b c} (p : S.P i a b c)
      (x : (N.atShape P.shape).X a) (y : (N.atShape P.shape).X b),
    Common E (draw P u ((N.atShape P.shape).op p x y))
      (point (root p (total N P x) (total N P y)))
  cover : ∀ z, (∃ v, Nonempty (E (point v) z)) ∨
    ∃ (P : Profile n) (k : P.large) (a : B) (x : (N.atShape P.shape).X a),
      Nonempty (E (draw P k x) z)

def close {N : System S (site 0)} (F : Frame N E) : Display (headLayer N) where
  Obj := T
  arrow := E
  total := F.read
  active := F.same
  binary := F.point
  value := F.binary
  join := F.joint
  cut z := by
    rcases F.cover z with h|⟨P,k,_⟩
    · exact h
    · exact (k trivial).elim

end
end WeakUnits.Cells.Native.RootGraph
