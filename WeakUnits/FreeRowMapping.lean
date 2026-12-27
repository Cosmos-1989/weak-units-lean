module
public import WeakUnits.JointIndexFree
public import WeakUnits.DeltaRows
public import WeakUnits.PulledGenerators

@[expose] public section

/-! # Parameterized maps from one freely generated row -/

namespace WeakUnits.Theta.Positive.Rect
open Site SmallObject
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
open Prolong.Full.InnerIndex (lane laneMap move)
open Indexed.JointSite
noncomputable section
variable {C : Cat} {P Q : Pre C} {R T : Pre (delta C)} {a b m n : Nat}
namespace Rows

abbrev free (b : Nat) (P : Pre C) := bundle (Free.obj (J := ordinal) b P)

def freeMap (b : Nat) (p : Transform P Q) : Transform (free b P) (free b Q) :=
  transform (Free.map (J := ordinal) b p)

def freeTest (b : Nat) (i : Test C) : Test (delta C) where
  src := free b i.src
  dst := free b i.dst
  inc := freeMap b i.inc
  mono x := Free.mono (J := ordinal) b i.inc i.mono x.1 x.2

def generate (f : Transform P (lane T b)) : Transform (free b P) T :=
  joined (Free.expand (T := view T) (b := b) f)

def takeRow (f : Transform (free b P) T) : Transform P (lane T b) :=
  Free.reduce (T := view T) (b := b) (restrict f)

theorem take_generate (f : Transform P (lane T b)) : takeRow (generate (T := T) f) = f :=
  Transform.ext fun _ _ _ => (view T).one _

theorem generate_take (f : Transform (free b P) T) : generate (takeRow f) = f := by
  apply Transform.ext
  intro x n t
  exact ((restrict f).natural t.1 (Arrow.ident b,t.2)).symm

def pair (b : Nat) (P : Pre C) (K : Simp) :
    Transform ((free b P).tensor K) (free b (P.tensor K)) where
  val _ := ⟨fun t => (t.1.1,t.1.2,t.2),fun _ _ => rfl⟩
  natural _ _ := rfl

def unpair (b : Nat) (P : Pre C) (K : Simp) :
    Transform (free b (P.tensor K)) ((free b P).tensor K) where
  val _ := ⟨fun t => ((t.1,t.2.1),t.2.2),fun _ _ => rfl⟩
  natural _ _ := rfl

def freeIso (b : Nat) (P : Pre C) (T : Pre (delta C)) :
    SimpIso (P.maps (lane T b)) ((free b P).maps T) where
  to := ⟨fun f => (pair _ _ _).thenMap (generate (T := T) f),fun _ _ => rfl⟩
  inv := ⟨fun f => takeRow ((unpair _ _ _).thenMap f),fun _ _ => rfl⟩
  left f := take_generate (T := T) f
  right {n} f := congrArg (fun u => (pair b P (Pasting.simplex n)).thenMap u)
    (generate_take ((unpair b P (Pasting.simplex n)).thenMap f))

theorem free_extends (i : Test C) (b : Nat) :
    Extends (freeTest b i).inc T ↔ Extends i.inc (lane T b) := by
  constructor
  · intro k f
    obtain ⟨g,e⟩ := k (generate (T := T) f)
    exact ⟨takeRow g,(congrArg (takeRow (b := b) (P := i.src)) e).trans (take_generate f)⟩
  intro k f
  obtain ⟨g,e⟩ := k (takeRow (b := b) (P := i.src) f)
  exact ⟨generate (T := T) g,(congrArg (generate (T := T) (b := b)) e).trans (generate_take f)⟩

theorem free_valid (i : Test C) (b : Nat) (k : TrivialFibration (i.inc.into (lane T b))) :
    TrivialFibration ((freeTest b i).inc.into T) := by
  have e : ((freeTest b i).inc.into T) =
      (((freeIso b i.dst T).inv.thenMap (i.inc.into (lane T b))).thenMap
        (freeIso b i.src T).to) :=
    Pasting.Map.ext fun q => (congrArg ((freeTest b i).inc.into T).app
      ((freeIso b i.dst T).right q)).symm
  rw [e]
  intro K U V j
  exact Pasting.TrivialFibration.seq
    (Pasting.TrivialFibration.seq (freeIso b i.dst T).symm.trivial k)
    (freeIso b i.src T).trivial j

end Rows
end
end WeakUnits.Theta.Positive.Rect
