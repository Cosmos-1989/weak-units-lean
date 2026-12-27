module
public import WeakUnits.FiniteTowerDK

@[expose] public section

/-! # The strict maps of two fixed towers form a small set

The inductive presentation varies over all possible boundary types.
For a fixed pair of towers a map is encoded by nested dependent pairs
of functions on the fibres. Encoding and decoding are mutually inverse.
-/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {f : FaceMap S T}
namespace Tower.Strict
variable {U : Tower w S n} {V : Tower w T n} {L : Tower w R n} {g : FaceMap T R}

def Code : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    FaceMap S T → Tower w S n → Tower w T n → Type
  | _,_,_,_,_,_,f,.last A,.last A' => Step f A A'
  | _,_,_,_,_,_,f,.step _ A U,.step _ A' V => Σ p : Step f A A', Code p.next U V

def encode : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap S T} → {U : Tower w S n} → {V : Tower w T n} → Strict f U V → Code f U V
  | _,_,_,_,_,_,_,_,_,.last p => p
  | _,_,_,_,_,_,_,_,_,.step p q => ⟨p,encode q⟩

def decode : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap S T} → {U : Tower w S n} → {V : Tower w T n} → Code f U V → Strict f U V
  | _,_,_,_,_,_,_,.last _,.last _,p => .last p
  | _,_,_,_,_,_,_,.step _ _ _,.step _ _ _,a => .step a.1 (decode a.2)

theorem decode_encode (p : Strict f U V) : decode (encode p) = p := by
  induction p with
  | last => rfl
  | step u _ ih => exact congrArg (step u) ih

theorem encode_decode (a : Code f U V) : encode (decode a) = a := by
  induction U generalizing C with
  | last A => cases V; rfl
  | step h A U ih =>
    cases V with
    | step _ _ V =>
      rcases a with ⟨p,q⟩
      exact congrArg (fun t : Code p.next U V => (⟨p,t⟩ : Σ j : Step _ _ _, Code j.next U V)) (ih q)

end Tower.Strict
end Native
end
end WeakUnits.Cells
