module
public import WeakUnits.ExactInclusion

@[expose] public section

/-! # Recovering a lower-dimensional label on the whole skeleton -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite Cells.Native.Levels
open PureSite.Term (skeletonOf on_skeleton)
variable {U : SetPre (siteCat n)} {V : SetPre (siteCat (n+1))}
    {Z : Pre (siteCat (n+1))}

abbrev upMap {x y : Augmented.Shape (region n)} (f : (siteCat n).hom (some x) (some y)) :
    (siteCat (n+1)).hom (up x) (up y) :=
  ⟨(Lower.included n).map f.val,(Lower.included n).keep f.property⟩

theorem up_low (x : Augmented.Shape (region n)) : low (n+1) (up x) := Reduction.low_obj n _

theorem up_injective : Function.Injective (@up n) := by
  intro x y h
  exact Subtype.ext ((Lower.embedding n).injective
    (congrArg Subtype.val (Option.some.inj h)))

theorem up_covers {x : (siteCat (n+1)).Obj} (t : x ≠ (siteCat (n+1)).pt)
    (p : low (n+1) x) : ∃ y : Augmented.Shape (region n), up y = x := by
  cases x with
  | none => exact (t rfl).elim
  | some x =>
    obtain ⟨y,e⟩ := (Lower.same n).onto ⟨x,p⟩
    exact ⟨y,congrArg some (congrArg Subtype.val e)⟩

theorem up_full {x y : Augmented.Shape (region n)} (g : (siteCat (n+1)).hom (up x) (up y)) :
    ∃ f, upMap (x := x) (y := y) f = g := by
  obtain ⟨f,h⟩ := (Lower.embedding n).full (x := x.val) (y := y.val) g.val
  have k := (Lower.positive n f).mp (h.symm ▸ g.property)
  exact ⟨⟨f,k⟩,Subtype.ext h⟩

structure Coordinates (U : SetPre (siteCat n)) (V : SetPre (siteCat (n+1))) where
  inc : ∀ {x : Augmented.Shape (region n)}, U.obj (some x) → V.obj (up x)
  inj : ∀ x, Function.Injective (@inc x)
  onto : ∀ x, Function.Surjective (@inc x)
  natural : ∀ {x y : Augmented.Shape (region n)} (f : (siteCat n).hom (some x) (some y))
    (s : U.obj (some y)), inc (U.res f s) = V.res (upMap f) (inc s)

namespace Coordinates
variable (d : Coordinates U V)

theorem low {x : Augmented.Shape (region n)} (s : U.obj (some x)) :
    (skeletonOf V).has (d.inc s) :=
  (on_skeleton _).mpr ⟨fun h => (nomatch h),up_low x⟩

def lift (q : NatMap U ((Lower.restrict Z).level k)) {x : (siteCat (n+1)).Obj}
    (v : V.obj x) (y : Augmented.Shape (region n)) (e : up y = x) : (Z.obj x).obj k :=
  e ▸ (show (Z.obj (up y)).obj k from q.app ((d.onto y (e.symm ▸ v)).choose))

def extend (q : NatMap U ((Lower.restrict Z).level k)) {x : (siteCat (n+1)).Obj}
    (v : V.obj x) (h : (skeletonOf V).has v) : (Z.obj x).obj k :=
  let t := (on_skeleton v).mp h
  let r := up_covers t.1 t.2
  d.lift (Z := Z) q v r.choose r.choose_spec

theorem value (q : NatMap U ((Lower.restrict Z).level k))
    {x : Augmented.Shape (region n)} (s : U.obj (some x)) :
    d.extend (Z := Z) q (d.inc s) (d.low s) = q.app s := by
  suffices ∀ y (e : up y = up x), d.lift (Z := Z) q (d.inc s) y e = q.app s from this _ _
  intro y e
  obtain rfl := up_injective e
  exact congrArg (@q.app (some y)) (d.inj y (d.onto y (d.inc s)).choose_spec)

def skin (q : NatMap U ((Lower.restrict Z).level k)) :
    Site.Label (skeletonOf V) (Z.level k) where
  val := d.extend (Z := Z) q
  natural := by
    intro a b f s h
    obtain ⟨y,rfl⟩ := up_covers h.1 ((on_skeleton s).mp h).2
    obtain ⟨v,rfl⟩ := d.onto y s
    have l := (skeletonOf V).stable f h
    obtain ⟨x,rfl⟩ := up_covers l.1 ((on_skeleton _).mp l).2
    obtain ⟨g,rfl⟩ := up_full f
    have e : V.res (upMap g) (d.inc v) = d.inc (U.res g v) := (d.natural g v).symm
    refine Eq.trans ?_ ((q.natural g v).trans (congrArg (Z.act (upMap g)).app
      (d.value (Z := Z) q v).symm))
    suffices ∀ (t : V.obj (up x)) (h : (skeletonOf V).has t), t = d.inc (U.res g v) →
        d.extend (Z := Z) q t h = q.app (U.res g v) from this _ _ e
    rintro _ _ rfl
    exact d.value (Z := Z) q _

theorem ext {F : SetPre (siteCat (n+1))} {r s : Site.Label (skeletonOf V) F}
    (h : ∀ {x : Augmented.Shape (region n)} (t : U.obj (some x)),
      r.val _ (d.low t) = s.val _ (d.low t)) : r = s := by
  apply Site.Label.ext
  intro a v k
  obtain ⟨x,rfl⟩ := up_covers k.1 ((on_skeleton v).mp k).2
  obtain ⟨t,rfl⟩ := d.onto x v
  exact h t

end Coordinates

end
end WeakUnits.Theta.Indexed
