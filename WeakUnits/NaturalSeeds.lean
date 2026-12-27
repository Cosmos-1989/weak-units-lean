module
public import WeakUnits.GeneratorSections

@[expose] public section

/-! # Pasting a diagram of generator paths on top of a prescribed natural path -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b : J.Obj} {x y z : C.Obj} {m n k : Nat}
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
variable {I : J.Obj → Type} {P : J.Obj → Native.System Cells.initial.{0} (site (n+1))}
    {U : Source J (siteCat n)} {T : Target J (siteCat (n+1))}
    {l : ∀ a, Alphabet (P a) (I a)}
    {M : Action J (fun a => pureNerve (P a)) (fun a => (l a).core)}
    {d : ∀ a, Coordinates (U.obj a) (pureNerve (P a))}
    {q : (maps U T.lower).obj 1} {e : Fin 2 → (maps M.total T).obj 0}
    {u : ∀ a, I a → ((T.obj a).obj (peak (n+1))).obj 1}

structure Coherent (M : Action J (fun a => pureNerve (P a)) (fun a => (l a).core))
    (d : ∀ a, Coordinates (U.obj a) (pureNerve (P a))) (q : (maps U T.lower).obj 1)
    (e : Fin 2 → (maps M.total T).obj 0)
    (u : ∀ a, I a → ((T.obj a).obj (peak (n+1))).obj 1) : Prop where
  lower : ∀ {a b} (f : J.Hom a b) {x : Augmented.Shape (region n)}
    (s : (U.obj b).obj (some x)),
    (M.res f).app ((d b).inc s) = (d a).inc ((U.res f).app s)
  sends : ∀ {a b} (f : J.Hom a b) (i : I b), ∃ j,
    (M.res f).app ((l b).letter i) = (l a).letter j ∧
    ((T.res f).val (peak (n+1))).app (u b i) = u a j
  oldEnds : ∀ a j {x : Augmented.Shape (region n)} (s : (U.obj a).obj (some x)),
    ((e j).val a).app ((d a).inc s) = atEnd (X := (T.obj a).obj (up x)) ((q.val a).app s) j
  newEnds : ∀ a j (i : I a), ((e j).val a).app ((l a).letter i) = atEnd (u a i) j

namespace Coherent
variable (c : Coherent M d q e u)
    {r : ∀ a, Site.Label (l a).core ((T.obj a).level 1)}
    (h : ∀ a, Reads (l a) (d a) (q.val a) (u a) (r a))

include c h in
theorem natural (f : J.Hom a b) {x} (s : (M.seeds.obj b).obj x) :
    (r a).map.app ((M.seeds.res f).app s) = ((T.res f).val x).app ((r b).map.app s) := by
  let v := ((M.seeds.res f).seq (r a).map).onPart
  let w := (r b).post ((T.res f).level 1)
  have z : v = w := by
    apply ext (l b) (d b)
    · intro y t
      exact ((r a).congr _ (old _ _ _) (c.lower f t)).trans
        (((h a).1 _).trans ((q.natural f t).trans
          (congrArg ((T.res f).val (up y)).app ((h b).1 t).symm)))
    intro i
    obtain ⟨j,a₁,b₁⟩ := c.sends f i
    exact ((r a).congr _ (letter _ j) a₁).trans (((h a).2 j).trans
      (b₁.symm.trans (congrArg ((T.res f).val _).app ((h b).2 i).symm)))
  exact Site.Label.at_eq z s.val s.property

def join : (maps M.seeds T).obj 1 :=
  ⟨fun a => (r a).map,fun f s => c.natural h f s⟩

theorem ends (j) : (project M.embed T).app (e j) = atEnd (c.join h) j := by
  apply Section.ext
  intro a
  apply Site.NatMap.ext
  intro x s
  let p := ((M.embed.val a).seq ((e j).val a)).onPart
  let t := ((atEnd (c.join h) j).val a).onPart
  have z : p = t := by
    apply ext (l a) (d a)
    · intro y v
      exact (c.oldEnds a j v).trans (congrArg (fun w => atEnd (X := (T.obj a).obj (up y)) w j)
        ((h a).1 v).symm)
    intro i
    exact (c.newEnds a j i).trans
      (congrArg (fun w => atEnd (X := (T.obj a).obj (peak (n+1))) w j) ((h a).2 i).symm)
  exact Site.Label.at_eq z s.val s.property

theorem extend (b : Border L H)
    (a : ∀ i, Agrees (l i) (d i) (q.val i) (u i) b)
    (p : ∀ g : (maps M.seeds T).obj 1,
      (∀ j, (project M.embed T).app (e j) = atEnd g j) → M.Extends e g)
    (c : Coherent M d q e u) :
    ∃ w : (maps M.total T).obj 1, (∀ j, atEnd w j = e j) ∧
      (∀ i {x : Augmented.Shape (region n)} (s : (U.obj i).obj (some x)),
        (w.val i).app ((d i).inc s) = (q.val i).app s) ∧
      ∀ i t, (w.val i).app ((l i).letter t) = u i t := by
  let f := fun i => paste _ _ _ _ _ (a i)
  let v := fun i => (f i).choose_spec
  obtain ⟨w,s,g⟩ := (p (c.join v) (c.ends v)).1
  refine ⟨w,s,?_,?_⟩
  · intro i x t
    exact (congrArg (fun z : Section M.seeds T 1 =>
      (z.val i).app ⟨_,old (l i) (d i) t⟩) g).trans ((v i).1 t)
  intro i t
  exact (congrArg (fun z : Section M.seeds T 1 =>
    (z.val i).app ⟨_,letter (l i) t⟩) g).trans ((v i).2 t)

end Coherent
end Seeds

end
end WeakUnits.Theta.Indexed
