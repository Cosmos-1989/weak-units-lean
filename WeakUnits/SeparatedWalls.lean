module
public import WeakUnits.StrictMaps

@[expose] public section

/-! # Disjoint components over a common boundary signature -/
namespace WeakUnits.Cells.Native.Union
open Fibres
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}

structure Separated (f : ∀ i, FaceMap (S i) T) : Prop where
  same : ∀ {i j} {a : C i} {b : C j} {k c},
    T.P k ((f i).map a) ((f j).map b) c → i = j
  lift : ∀ {i} {a b : C i} {k c},
    T.P k ((f i).map a) ((f i).map b) c → ∃ z, (S i).P k a b z

inductive At (f : ∀ i, FaceMap (S i) T) (A : ∀ i, Layer (S i)) : B → Type
  | put (i : I) (a : C i) (x : (A i).X a) : At f A ((f i).map a)

def output {i k a b z c} (p : T.P k ((f i).map a) ((f i).map b) z)
    (q : (S i).P k a b c) (x : (A i).X a) (y : (A i).X b) : At f A z :=
  (T.unique ((f i).joint q) p) ▸ At.put i c ((A i).op q x y)

theorem output_eq {i k a b c t} (p : (S i).P k a b c)
    (q : (S i).P k a b t) (x : (A i).X a) (y : (A i).X b) :
    output (A := A) (f := f) ((f i).joint p) q x y =
      At.put i c ((A i).op p x y) := by
  cases (S i).unique p q
  rfl

def multiply (s : Separated f) (A : ∀ i, Layer (S i)) : Ops (At f A) T.P := by
  intro k a b c p x y
  cases x with
  | put i u x =>
    cases y with
    | put j v y =>
      have e : i = j := s.same p
      subst j
      exact output (A := A) (f := f) p (s.lift p).choose_spec x y

theorem multiply_put (s : Separated f) {i k a b c} (p : (S i).P k a b c)
    (x : (A i).X a) (y : (A i).X b) :
    multiply s A ((f i).joint p) (.put i a x) (.put i b y) =
      .put i c ((A i).op p x y) :=
  output_eq (A := A) (f := f) p (s.lift ((f i).joint p)).choose_spec x y

end
end WeakUnits.Cells.Native.Union
