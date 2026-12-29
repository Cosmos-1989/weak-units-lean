module
public import WeakUnits.DiagramRise

@[expose] public section

/-! # The change of height detects stability along every transition -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Ordinary Indexed
noncomputable section
open Site.PathRestriction (Solves)
variable {J : Category.{0,0}} {C D E : Cat}
    {M : Source J C} {Z : Source J D} {W : Source J E}
open Collapse
variable {n : Nat} {X Y : SetPre (siteCat n)}
    {P Q : SetPre (siteCat (n+1))}

theorem Slice.sends {f : NatMap X Y} {g : NatMap P Q}
    (s : Slice X P) (r : Slice Y Q)
    (p : EmptyEnd X) (q : EmptyEnd Y) (i : EmptyEnd P) (j : EmptyEnd Q)
    (h : P.obj (peak (n+1)) → False) (k : Q.obj (peak (n+1)) → False)
    (w : ∀ x t, g.app (s.atShape x t) = r.atShape x (f.app t))
    (U V : Pre (siteCat (n+1))) (A : Part X) (B : Part Y) :
    Sends g ((s.domains p i h U).part A) ((r.domains q j k V).part B) ↔ Sends f A B := by
  constructor
  · intro m c t ht
    cases c with
    | none => exact (p t).elim
    | some x =>
      have l := m _ ((s.domain_iff p i h (T := U) x t).mpr ht)
      exact (r.domain_iff q j k (T := V) x (f.app t)).mp
        ((congrArg ((r.domains q j k V).part B).has (w x t)).mp l)
  intro m c t ht
  obtain ⟨x,rfl⟩ := from_below i h t
  obtain ⟨t,rfl⟩ := s.surjective x t
  apply (congrArg ((r.domains q j k V).part B).has (w x t)).mpr
  exact (r.domain_iff q j k (T := V) x (f.app t)).mpr
    (m _ ((s.domain_iff p i h (T := U) x t).mp ht))

def advance {A : Source J (siteCat n)} {B : Source J (siteCat (n+1))}
    (s : ∀ a, Slice (A.obj a) (B.obj a)) (p : ∀ a, EmptyEnd (A.obj a))
    (i : ∀ a, EmptyEnd (B.obj a)) (h : ∀ a, (B.obj a).obj (peak (n+1)) → False)
    (w : ∀ {a b} (f : J.Hom a b) x t, (B.res f).app ((s b).atShape x t) =
      (s a).atShape x ((A.res f).app t)) (T : Indexed.Target J (siteCat (n+1))) : Rise A B where
  part a := ((s a).domains (p a) (i a) (h a) (T.obj a)).part
  injective _ := part_injective _
  onto a := onto (s a) (p a) (i a) (h a)
  below a x y := by
    let F := (s a).domains (p a) (i a) (h a) (T.obj a)
    exact ⟨fun e => F.reflect e,fun e => F.mono e⟩
  arrow f := Slice.sends _ _ _ _ _ _ _ _ (w f) _ _

end
end WeakUnits.Theta.Positive.PureSite.Extension
