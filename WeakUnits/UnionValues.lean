module
public import WeakUnits.UnionProduct

@[expose] public section

/-! # Uniqueness and stability of glued product values -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Boxes
variable {i : Map A B} {j : Map X Y}
    {a : Map (times A Y) Z} {b : Map (times B X) Z}

theorem At.cases_at {x : (times B Y).obj n} {z} (h : At i j a b x z) :
    (∃ s, i.app s = x.1 ∧ a.app (m := n) (s,x.2) = z) ∨
    (∃ t, j.app t = x.2 ∧ b.app (m := n) (x.1,t) = z) := by
  cases h with
  | west s => exact .inl ⟨s,rfl,rfl⟩
  | south x t => exact .inr ⟨t,rfl,rfl⟩

theorem At.move {x : (times B Y).obj n} {z} (h : At i j a b x z) (u : Arrow k n) :
    At i j a b ((times B Y).act u x) (Z.act u z) := by
  cases h with
  | west s t =>
    have q := At.west (i := i) (j := j) (a := a) (b := b) (A.act u s) (Y.act u t)
    change At i j a b (n := k) (_,_) (a.app ((times A Y).act u (s,t))) at q
    erw [i.natural,a.natural] at q
    exact q
  | south s t =>
    have q := At.south (i := i) (j := j) (a := a) (b := b) (B.act u s) (X.act u t)
    change At i j a b (n := k) (_,_) (b.app ((times B X).act u (s,t))) at q
    erw [j.natural,b.natural] at q
    exact q

theorem unique (hi : ∀ n, Function.Injective (@i.app n))
    (hj : ∀ n, Function.Injective (@j.app n)) (e : Pair i j a b)
    {x : (times B Y).obj n} {z t} (h : At i j a b x z) (k : At i j a b x t) : z = t := by
  rcases h.cases_at with ⟨s,v,rfl⟩|⟨s,v,rfl⟩ <;> rcases k.cases_at with ⟨l,u,rfl⟩|⟨l,u,rfl⟩
  · rw [hi _ (v.trans u.symm)]
  · rw [← u,← v]
    exact e s l
  · rw [← u,← v]
    exact (e l s).symm
  rw [hj _ (v.trans u.symm)]

noncomputable def glue (hi : ∀ n, Function.Injective (@i.app n))
    (hj : ∀ n, Function.Injective (@j.app n)) (e : Pair i j a b) : PastingOf i j a b where
  map :=
    { val := fun x h => (nonempty (a := a) (b := b) x h).choose
      natural := fun u _ h => unique hi hj e (nonempty _ ((union i.range j.range).stable u h)).choose_spec
        ((nonempty _ h).choose_spec.move u) }
  west x _ := unique hi hj e (nonempty _ (.inl ⟨x,rfl⟩)).choose_spec (.west _ _)
  south _ y := unique hi hj e (nonempty _ (.inr ⟨y,rfl⟩)).choose_spec (.south _ _)

end Boxes
end WeakUnits.Pasting
