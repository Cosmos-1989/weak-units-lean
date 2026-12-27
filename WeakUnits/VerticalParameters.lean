module
public import WeakUnits.PowerTransposition

@[expose] public section

/-! # The vertical enrichment and its lifting adjunction -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {T : Space.{w} 0} {S : Space.{z} 0}
    {f : Hom A B}

def vert (n : Nat) (T : Space.{w} 0) : Space.{w} n where
  pt _ k := T.pt () k
  res _ s t := T.res () s t
  ident _ := T.ident _
  comp _ _ _ _ _ := T.comp () () _ _ _

def side (n : Nat) (U : Part T) : Part (vert n T) where
  has x := U.has x
  stable _ s _ h := U.stable () s h

def atZero (A : Space.{u} n) : Space.{u} 0 where
  pt _ k := A.pt (zero n) k
  res _ s t := A.res (Op.ident _) s t
  ident x := A.ident x
  comp _ _ s t x := by
    have d := A.comp (Op.ident (zero n)) (Op.ident _) s t x
    rw [Op.id_comp] at d
    exact d

def zeroMap (f : Hom A B) : Hom (atZero A) (atZero B) :=
  ⟨fun x => f.app x, fun _ s x => f.nat (Op.ident _) s x⟩

def spread (a : Hom T (atZero A)) : Hom (vert n T) A where
  app {p k} x := A.res (Op.drop p) (Delta.ident k) (a.app x)
  nat := by
    intro p q k l b s x
    refine (congrArg (A.res (Op.drop p) (Delta.ident k)) (a.nat () s x)).trans ?_
    have d := A.comp (Op.drop p) (Op.ident _) (Delta.ident k) s (a.app x)
    have e := A.comp b (Op.drop q) s (Delta.ident l) (a.app x)
    rw [Op.comp_id] at d
    rw [Op.comp_drop] at e
    exact d.trans e.symm

def narrow (a : Hom (vert n T) A) : Hom T (atZero A) :=
  ⟨fun x => a.app x,fun _ s x => a.nat (Op.ident _) s x⟩

theorem spread_narrow (a : Hom (vert n T) A) : spread (narrow a) = a := by
  apply Hom.ext
  intro p k x
  exact (a.nat (Op.drop p) (Delta.ident k) x).symm.trans
    (congrArg a.app (T.ident (p := ()) x))

theorem narrow_spread (a : Hom T (atZero A)) : narrow (spread a) = a := by
  apply Hom.ext
  intro p k x
  change A.res (Op.drop (zero n)) (Delta.ident k) (a.app x) = _
  rw [← Op.to_zero (Op.ident (zero n))]
  exact A.ident _

theorem spread_post (a : Hom T (atZero A)) (f : Hom A B) :
    spread (a.comp (zeroMap f)) = (spread a).comp f :=
  Hom.ext fun x => (f.nat _ _ (a.app x)).symm

theorem side_lift {U : Part T} (d : Lift (side n U) f) : Lift U (zeroMap f) := by
  intro a b h
  have e : (spread a).comp f = (incl (side n U)).comp (spread b) := by
    rw [← spread_post,h]
    rfl
  obtain ⟨v,i,j⟩ := d _ _ e
  exact ⟨narrow v,(congrArg (narrow (T := U.obj)) i).trans (narrow_spread a),
    (congrArg narrow j).trans (narrow_spread b)⟩

theorem lift_side {U : Part T} (d : Lift U (zeroMap f)) : Lift (side n U) f := by
  intro a b h
  have e : (narrow (T := U.obj) a).comp (zeroMap f) = (incl U).comp (narrow b) := congrArg (narrow (T := U.obj)) h
  obtain ⟨v,i,j⟩ := d _ _ e
  exact ⟨spread v,(congrArg spread i).trans (spread_narrow (T := U.obj) a),by
    rw [← spread_post,j,spread_narrow]⟩

end
end WeakUnits.Rezk.Kan
