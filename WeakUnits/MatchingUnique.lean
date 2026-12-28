module
public import WeakUnits.MatchedHoms

@[expose] public section

/-! # Uniqueness of the entire chain of prescribed boundaries -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

def prevBox : ∀ {m : Nat} {W : Pre (grid m)}, Boxes U m W →
    Option (Σ S : Pre (grid (m+1)), Boxes U (m+1) S × Pair (C := grid m) S)
  | _, _, .root => none
  | _, _, .step b z => some ⟨_,b,z⟩

def prevHom : ∀ {m : Nat} {Z : Space.{0} m}, Homs X m Z →
    Option (Σ A : Space.{0} (m+1), Homs X (m+1) A × Tuple A 1)
  | _, _, .root => none
  | _, _, .step h a => some ⟨_,h,a⟩

variable {W : Pre (grid m)} {Z : Space.{0} m}
    {p : Link U X} {b : Boxes U m W} {u : Homs X m Z} {l : Link W Z}

theorem Matches.grid_unique (v : Matches p b u l)
    {D : Pre (grid m)} {d : Boxes U m D} {Y : Space.{0} m} {h : Homs X m Y} {r : Link D Y} (w : Matches p d h r)
    (e : (⟨W,b⟩ : Σ E, Boxes U m E) = ⟨D,d⟩) :
    Z = Y ∧ HEq u h ∧ HEq l r := by
  induction v with
  | root =>
    cases w with
    | step => cases e
    | root => exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  | @step k S A b h l v a ih =>
    cases w with
    | root => cases e
    | step w a' =>
      have eq := Option.some.inj (congrArg (fun z : Σ E, Boxes U k E => prevBox z.2) e)
      obtain ⟨rfl,t⟩ := Sigma.mk.inj eq
      obtain ⟨rfl,z⟩ := Prod.mk.inj (eq_of_heq t)
      obtain ⟨rfl,f,g⟩ := ih w rfl
      cases eq_of_heq f
      cases eq_of_heq g
      cases Link.grid_one _ z
      exact ⟨rfl,HEq.rfl,HEq.rfl⟩

theorem Matches.hom_unique (v : Matches p b u l)
    {D : Pre (grid m)} {d : Boxes U m D} {Y : Space.{0} m} {h : Homs X m Y} {r : Link D Y} (w : Matches p d h r)
    (e : (⟨Z,u⟩ : Σ E, Homs X m E) = ⟨Y,h⟩) :
    W = D ∧ HEq b d ∧ HEq l r := by
  induction v with
  | root =>
    cases w with
    | step => cases e
    | root => exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  | @step k S A b h l v a ih =>
    cases w with
    | root => cases e
    | step w a' =>
      have eq := Option.some.inj (congrArg (fun z : Σ E, Homs X k E => prevHom z.2) e)
      obtain ⟨rfl,t⟩ := Sigma.mk.inj eq
      obtain ⟨rfl,z⟩ := Prod.mk.inj (eq_of_heq t)
      obtain ⟨rfl,f,g⟩ := ih w rfl
      cases eq_of_heq f
      cases eq_of_heq g
      cases Link.set_one _ z
      exact ⟨rfl,HEq.rfl,HEq.rfl⟩

end
end WeakUnits.Tamsamani.Fibres
