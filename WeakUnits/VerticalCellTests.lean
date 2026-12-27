module
public import WeakUnits.RelativeCellAttachment

@[expose] public section

/-! # A vertical lifting criterion using subcomplexes of simplices -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Simplex
variable {B : Space.{0} 0} {X : Space.{v} 0} {Y : Space.{w} 0} {U : Part B}
    {f : Hom X Y}

abbrev disk (m : Nat) := simplex (n := 0) () m

def turn (B : Space.{0} 0) : Space.{0} 1 where
  pt p _ := B.pt () p.1
  res a _ x := B.res () a.1 x
  ident _ := B.ident _
  comp a b _ _ x := B.comp (p := ()) (q := ()) () () a.1 b.1 x

def turnPart (U : Part B) : Part (turn B) where
  has x := U.has x
  stable a _ _ d := U.stable () a.1 d

theorem exterior {P : Condition B X} (d : Partial P) (x : B.pt () m)
    (h : ∀ {j}, j < m → ∀ y : B.pt () j, (d.pull (Hom.id B)).has y) :
    d.Outside (vertex x) := by
  let A := turnPart (d.pull (Hom.id B))
  have l : Rows.Lower A m := fun {_} j {_ _} y => h j y
  rintro p k ⟨_,a⟩ ⟨_,b⟩ u e
  have t := l.unique (q := MG.key k) (k := 0) (z := (a,x)) (y := (b,x)) u e
  exact Prod.ext rfl (congrArg Prod.fst t)

theorem trivial (h : ∀ m (U : Part (disk m)), Lift U f) : Trivial f := by
  rintro ⟨B,U⟩ _
  apply maximal_lift
  intro b d _ w p m x
  induction m using Nat.strongRecOn with
  | ind m ih =>
    let s := vertex x
    let V := d.pull s
    have a : (d.read s).comp f = (incl V).comp (s.comp b) :=
      Hom.ext fun y => d.valid y.property.choose_spec
    obtain ⟨v,j,t⟩ := h m V _ _ a
    have e := d.attached (n := 0) s v w (exterior d x (fun l y => ih _ l y))
      (fun z => app_eq t z) j (p := ()) (k := m) ((),Delta.ident m)
    change (d.pull (Hom.id B)).has (B.res (Op.ident p) (Delta.ident m) x) at e
    rw [B.ident] at e
    exact e

end Simplex

end
end WeakUnits.Rezk.Kan
