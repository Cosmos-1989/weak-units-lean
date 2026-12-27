module
public import WeakUnits.SkeletonLevels

@[expose] public section

/-! # A label on the generators is uniquely determined by its new values and the old path -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels
open View
open PureSite.Term (skeletonOf on_skeleton)
variable {U : SetPre (siteCat n)} {Z : Pre (siteCat (n+1))}
    {P : Native.System Cells.initial.{0} (site (n+1))} {I : Type}
    {L : View n} {H : View (n+1)}

namespace Seeds
variable (l : Alphabet P I) (d : Coordinates U (pureNerve P))
    (q : NatMap U ((Lower.restrict Z).level k))
    (u : I → (Z.obj (peak (n+1))).obj k)

theorem old {x : Augmented.Shape (region n)} (s : U.obj (some x)) :
    l.core.has (d.inc s) := l.atomic.globes.old _ (d.low s)

theorem letter (i : I) : l.core.has (l.letter i) :=
  l.atomic.cell ⟨_,i,rfl⟩

theorem test {x} (s : (pureNerve P).obj x) (t : l.core.has s) (p : ¬ low (n+1) x) :
    x = peak (n+1) := l.atomic.shape p (t.2 p)

theorem new_letter (s : (pureNerve P).obj (peak (n+1))) (t : l.core.has s) :
    ∃ i, l.letter i = s :=
  (congrArg l.generated (PureSite.Term.total_peak s)).mp (t.2 (peak_high _))

theorem ext {F : SetPre (siteCat (n+1))} {r s : Site.Label l.core F}
    (h : ∀ {x : Augmented.Shape (region n)} (t : U.obj (some x)),
      r.val _ (old l d t) = s.val _ (old l d t))
    (j : ∀ i, r.val _ (letter l i) = s.val _ (letter l i)) : r = s := by
  have eq : r.restr l.atomic.globes.old = s.restr l.atomic.globes.old :=
    d.ext (fun v => h v)
  apply Site.Label.ext
  intro x t p
  by_cases a : low (n+1) x
  · exact Site.Label.at_eq eq _ ((on_skeleton t).mpr ⟨p.1,a⟩)
  obtain rfl := test l t p a
  obtain ⟨i,rfl⟩ := new_letter l t p
  exact j i

def Reads (s : Site.Label l.core (Z.level k)) : Prop :=
  (∀ {x : Augmented.Shape (region n)} (t : U.obj (some x)),
    s.val _ (old l d t) = q.app t) ∧ ∀ i, s.val _ (letter l i) = u i

variable (b : Border L H)

def Agrees : Prop := ∀ i a,
  (Z.act (b.sides.face a)).app (u i) =
    (d.skin (Z := Z) q).val ((pureNerve P).res (b.sides.face a) (l.letter i))
      ((on_skeleton _).mpr ⟨fun e => (nomatch e),up_low _⟩)

theorem paste (c : Agrees l d q u b) :
    ∃ s, Reads l d q u s := by
  let D := l.atomic.globes
  let v (w : Subtype l.generated) := Exists.choose w.property
  have val (w : Subtype l.generated) : l.letter (v w) = w.val := w.property.choose_spec
  have a (w : Subtype l.generated) :
      (evaluate Z ((bound _).sk (peak (n+1)))).app (u (v w)) =
        (Globes.rim D Z w).app (d.skin (Z := Z) q) := by
    apply b.detects
    intro j
    exact (c (v w) j).trans ((d.skin (Z := Z) q).congr _
      ((D.boundary w _).mpr ((bound _).source (b.sides.face j) (up_low _)))
      (congrArg ((pureNerve P).res (b.sides.face j)) (val w)))
  obtain ⟨s,h,g⟩ := Globes.join D (d.skin (Z := Z) q) (fun w => u (v w)) a
  refine ⟨s,fun t => (Site.Label.at_eq h _ (d.low t)).trans (d.value (Z := Z) q t),?_⟩
  intro i
  let w : Subtype l.generated := ⟨l.letter i,i,rfl⟩
  exact (s.congr _ (D.land w ((siteCat _).unit _)) ((pureNerve P).ident _).symm).trans
    ((g w).trans (congrArg u (l.injective (val w))))

end Seeds

end
end WeakUnits.Theta.Indexed
