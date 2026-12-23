module
public import WeakUnits.CribleFibrant
public import WeakUnits.CoreAssembly

@[expose] public section

/-! # A common category for the inert globes in the two sites -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {U : Subsite W}
  (r : Closed S U) (pt : S.globe C.pt) (all : ∀ x, S.globe x → U.mem x)
  {X : Pre C} {Y : Pre (allowed U)}

def disc {C : Cat} (S : Support C) (pt : S.globe C.pt) : Subsite (inside S) :=
  ⟨S.globe,pt⟩

theorem stable : Crible (disc S pt) := fun _ k g => S.subglobe k g

def subdisc (U : Subsite W) : Subsite (faces U S).arrows :=
  ⟨fun x => S.globe x.val,pt⟩

theorem stable_sub : Crible (subdisc pt U) :=
  fun _ k g => S.subglobe k g

def outer (X : Pre C) := (restrict (inside S) X).pull (disc S pt).root

theorem outer_fibrant (k : InjectiveFibrant X) : Fibrant (outer pt X) :=
  Crible.fibrant (stable pt) (faces_fibrant _ k)

def atDisc : Index (disc S pt).arrows (subdisc pt U).arrows where
  obj a := ⟨⟨a.val,all _ a.property⟩,a.property⟩
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep u := u

def back : Index (subdisc pt U).arrows (disc S pt).arrows where
  obj a := ⟨a.val.val,a.property⟩
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep u := u

def inner (r : Closed S U) (pt : S.globe C.pt) (all : ∀ x, S.globe x → U.mem x)
    (Y : Pre (allowed U)) : Space (disc S pt).arrows :=
  ((pullFaces r Y).pull (subdisc pt U).root).pull (atDisc pt all)

theorem inner_fibrant (k : InjectiveFibrant Y) : Fibrant (inner r pt all Y) := by
  have s : Fibrant ((pullFaces r Y).pull (subdisc pt U).root) := Crible.fibrant (stable_sub pt (U := U)) (pull_fibrant r k)
  intro P Q a i t b
  obtain ⟨d,h⟩ := s (a.pull (back pt (U := U))) (fun _ => i _) (fun _ => t _)
    (b.pull (back pt (U := U)))
  exact ⟨d.pull (atDisc pt all),congrArg (fun f => Mor.pull f (atDisc pt all)) h⟩

def cut (U : Subsite W) (X : Pre C) : Pre (allowed U) :=
  presheaf ((restrict W X).pull U.root)

def track (u : Transform (cut U X) Y) : Mor (outer pt X) (inner r pt all Y) where
  val x := u.val (coord U ⟨x.val,all _ x.property⟩)
  natural {x y _} f k := u.natural (leg U (x := ⟨x.val,all _ x.property⟩)
    (y := ⟨y.val,all _ y.property⟩) f (r.embed _ k))

end Augmented
end
end WeakUnits.Theta.Positive
