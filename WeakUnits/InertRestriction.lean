module
public import WeakUnits.AugmentedPresheaf

@[expose] public section

/-! # Restriction to the inert faces via unique active factorization -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

def inside (S : Support C) : Wide C where
  has := S.inert
  unit := S.inert_id
  comp := S.inert_mul

def forms (S : Support C) : Forms (inside S) where
  reduced := S.active
  split f := ⟨S.image f,S.principal f,S.embed f,S.spec f⟩
  unique := S.unique

theorem faces_fibrant (S : Support C) {X : Pre C} (k : InjectiveFibrant X) :
    Fibrant (restrict (inside S) X) :=
  (forms S).restrict_fibrant k

variable {S : Support C} {U : Subsite W}

def faces (U : Subsite W) (S : Support C) : Subsite (inside S) := ⟨U.mem,U.pt⟩

def pullFaces (r : Closed S U) (X : Pre (allowed U)) : Space (faces U S).arrows where
  obj x := X.obj (coord U x)
  act f h := X.act (leg U f (r.embed _ h))
  ident := X.ident
  comp f g h k := X.comp (leg U f (r.embed _ h)) (leg U g (r.embed _ k))

def compareFaces (r : Closed S U) {X Y : Pre (allowed U)} (u : Transform X Y) :
    Mor (pullFaces r X) (pullFaces r Y) where
  val x := u.val (coord U x)
  natural f h := u.natural (leg U f (r.embed _ h))

variable (r : Closed S U)

def spread (P : Space (faces U S).arrows) : Space (inside (system r)) where
  obj := obj P
  act := by
    intro x y f k
    cases y with
    | none => exact ⟨fun t => Empty.elim t,fun _ t => Empty.elim t⟩
    | some y =>
      cases x with
      | none => cases f
      | some x => exact P.act f.val k
  ident := by
    intro x n t
    cases x with
    | none => cases t
    | some x => exact P.ident t
  comp := by
    intro x y z n f g h k t
    cases z with
    | none => cases t
    | some z =>
      cases y with
      | none => cases g
      | some y =>
        cases x with
        | none => cases f
        | some x => exact P.comp f.val g.val h k t

end Augmented
end
end WeakUnits.Theta.Positive
