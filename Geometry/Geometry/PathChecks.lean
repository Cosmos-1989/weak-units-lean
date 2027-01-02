module
public import Geometry.PathClaims

@[expose] public section

/-! # Proofs of the path and diagram claims -/

namespace WeakUnits.Paper
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Term (Cell presentations)
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Geometry Geometry.Sites
noncomputable section

theorem check_9_1 : item_9_1 := Geometry.lemma_9_1

section Obstructions
open Prescribed
open Term.Colimit
open Pasting.Fillers (Acyclic)

theorem check_9_2 : item_9_2 := by
  unfold item_9_2
  intro test X Z k t r
  have verify {n : ℕ} {P : SetPre (siteCat n)} {p : Cell P} {Y : Pre (siteCat n)}
      {d : ℕ} (q : LocalExtension.OnMaps p Y d) : test p Y d := by
    refine ⟨q.1,fun A b a h => ?_⟩
    obtain ⟨w,v⟩ := (q.2 A).2 b a h
    obtain ⟨s⟩ := Acyclic.point v.test.criterion.choices.1
    obtain ⟨c⟩ := v.test.criterion.choices.2.2 s
    obtain ⟨u⟩ := Acyclic.point v.test.criterion.choices.2.1
    exact ⟨w,v.test.transport,⟨s,c,u,(v.test.criterion.level s).2,v.null c u,
      fun e => v.period e c u⟩,v.test.change,v.automatic,
      fun m => ⟨v.fills m,v.contractible.mp m⟩⟩
  obtain ⟨x,y,z⟩ := FreeTowers.from_replacement k t r
  exact ⟨fun E p h => verify (x E p h),fun E F p h => verify (y E F p h),
    fun E F G p h => verify (z E F G p h)⟩

theorem check_9_3 : item_9_3 := by
  intro n P Q f p
  refine ⟨fun _ => Term.factor_image f,?_⟩
  intro A H a Y k e g h
  refine ⟨fun {_} c {_} d => Geometry.Extension.transported_square f A H a e g h c k d,?_⟩
  intro t routes v
  obtain ⟨s₀,b₀,c₀⟩ := H.choices_exist e g h k
  obtain ⟨s⟩ := Acyclic.point s₀
  obtain ⟨c⟩ := c₀ s
  obtain ⟨b⟩ := Acyclic.point b₀
  refine ⟨⟨s,c,b,Geometry.Extension.substitution_loops f A H a e g h c b t routes v⟩,?_⟩
  intro z
  obtain ⟨l,_,w⟩ := Geometry.Extension.kills_loops f A H a e g t routes v z h
  exact ⟨l,w⟩

end Obstructions

section Planar
open Cells.Native.FreeSource Cells.Plane Cells.Plane.Band Cells.Plane.Panel
open Wiring.Address

/-- Fix the actual column inclusion as one of the two inverse functors. -/
private theorem columns {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {p : Alphabet.Word (two G)} (h : Seamless (readDisk p)) :
    let g := Bar.seq (Picture.expand p) (Picture.toActual p)
    let f := Bar.seq (Picture.ofActual p) (Picture.compress h)
    Bar.seq f g = Bar.ident (presentations p) ∧
      Bar.seq g f = Bar.ident (Division.category (readDisk p)) := by
  constructor
  · change Bar.seq (Bar.seq (Picture.ofActual p)
      (Bar.seq (Picture.compress h) (Picture.expand p))) (Picture.toActual p) = _
    rw [Picture.compress_expand]
    exact Picture.read_actual_inv p
  change Bar.seq (Bar.seq (Picture.expand p)
    (Bar.seq (Picture.toActual p) (Picture.ofActual p))) (Picture.compress h) = _
  rw [Picture.actual_read_inv h]
  exact Picture.expand_compress h

theorem check_10_1 : item_10_1 := by
  intro O U G D p
  refine ⟨(Geometry.lemma_10_1 D p).1,fun h => ?_⟩
  have t := (Ports.connected_iff _ _).mp h
  refine ⟨?_,fun _ _ => Division.antisymm,_,_,(columns t).1,(columns t).2,fun _ => rfl⟩
  intro x
  obtain ⟨a,r⟩ := Picture.all_columns t (Picture.read x)
  exact ⟨a,(congrArg Picture.actual r).trans (Subst.Lifts.actual_read x)⟩

open Cells.Plane.SquareExample
open Geometry.IntegralChains.Example (integers)
open Pasting.Integral

theorem check_10_2 : item_10_2 := by
  let p := SquareExample.p
  have h : Seamless (readDisk p) := SquareExample.seamless
  let i := isoOfInverse (Bar.seq (Picture.expand p) (Picture.toActual p))
    (Bar.seq (Picture.ofActual p) (Picture.compress h)) (columns h).2 (columns h).1
  let z := (Primitive.mk SquareExample.loop SquareExample.cocycle SquareExample.period).carry i
  let R := IntegralPath.Period.realized integers z
  have l (n : ℤ) : R.r.hom (R.i.hom n) = n := ConcreteCategory.congr_hom R.retract n
  have j := Function.LeftInverse.injective l
  exact ⟨SquareExample.distinct,rfl,j,fun e => one_ne_zero (j (e.trans (map_zero R.i.hom).symm)),
    R.r.hom,l⟩

theorem check_10_3 : item_10_3 := by
  intro O E G p h d
  obtain ⟨K,t,y,j,R,f,u,i,e,n,_,b,_,s,v,m,w,l⟩ := Geometry.IntervalWords.lemma_10_3 h d
  exact ⟨K,t,y,j,R,f,u,i,e,n,b,s,v,m,w,l⟩

theorem check_10_4 : item_10_4 := by
  intro O U G D p _ h d
  exact Geometry.lemma_10_4 D h d

end Planar

section Relative
open Prescribed
open Theta.Positive.PureSite.Extension

theorem check_11_1 : item_11_1 := by
  intro O E F X Z k z u P Q p q l r a b t s m D i g h e f same w
  exact Universal.lemma_11_1 E F k z u p q l r a b t s m i e f same w

theorem check_11_2 : item_11_2 := by
  intro X Z k t r A p c solve relative
  have fixed {n : ℕ} {U : SetPre (siteCat n)} {V : Pre (siteCat n)}
      {Y : SetPre (siteCat 4)} {T : Part U} {F : Domains U V Y (extend Z)}
      {b : Fin 2 → (nerve Y ⟶ Z)} (w : Universal.Extensions T F b) : relative T F b :=
    ⟨w.whole.fixed,fun d => (w.family d).fixed⟩
  obtain ⟨x,y,z⟩ := Universal.theorem_11_2 k t r p c
  exact ⟨fun E a => fixed (x E a),fun E F a => fixed (y E F a),
    fun E F G a => fixed (z E F G a)⟩

end Relative

section Natural
open Diagrams
open Diagrams.Families
open Theta.Indexed (StrictAction)
open Theta.Indexed.Computads

theorem check_12_1 : item_12_1 := by
  intro J C Y A p h u c B lift
  have fixed {D : J → Four.{0}} {M : StrictAction (J := Index J) D}
      {d : Theta.Indexed.Span (J := Index J) B M}
      {q : TestDiagram (Theta.Indexed.View.height₄.source M)}
      (v : Families.Universal.OnSpan (T := Y) (B := B) (M := M) d q) : lift (M := M) d q := by
    have e : composites (T := Y) d = fun j =>
        along (Theta.Indexed.View.height₄.proj (d.leg j)) ≫ p j := by
      funext j
      exact congrArg (fun f => along (Theta.Indexed.View.height₄.proj (d.leg j)) ≫ f)
        (Families.recover (A := fun j => RecursiveSource.cells (A j)) p j)
    have a := v.whole
    rw [e] at a
    exact a
  obtain ⟨x,y,z⟩ := RecursiveSource.lemma_12_1 A p h u c
  exact ⟨fun {_} E {_} d m => fixed (x E d m),fun {_} E F {_} d m => fixed (y E F d m),
    fun {_} E F G {_} d m => fixed (z E F G d m)⟩

theorem check_12_2 : item_12_2 := by
  intro i
  exact ⟨fun f => Inert.mem f,(Inert.lemma_12_2 i).1,Inert.binary_local i⟩

theorem check_12_3 : item_12_3 := by
  intro J C Y A p h u c
  obtain ⟨M,f,l,_,w⟩ := RecursiveSource.proposition_12_3 A p h u c
  exact ⟨M,f,l,w⟩

end Natural
end
end WeakUnits.Paper
