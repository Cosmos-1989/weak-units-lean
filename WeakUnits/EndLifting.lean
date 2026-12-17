module
public import WeakUnits.HomotopyEnd

@[expose] public section

/-! # The homotopy end preserves objectwise Kan fibrations and trivial fibrations -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

variable {f : NatMap E F} {u : Below U V}
open Theta (times)

theorem anodyne_frame (n : Nat) (w : Vertical.Anodyne (inside U V)) :
    Vertical.Anodyne (inside ((sides V n).union (inner U n)) (inner V n)) := by
  intro T Z W k p
  let d := Vertical.box (boundary n).asPart W
  let pair {m} (t : V.space.obj m) (v : (Vertical.product (simplex n).asSpace Z).obj m) :
      (Vertical.product (inner V n).space Z).obj m := (⟨(v.1,t.val),t.property⟩,v.2)
  have convert {m} (t : V.space.obj m) (v : (Vertical.product (simplex n).asSpace Z).obj m)
      (b : (Vertical.box (inside U V) d).holds (t,v)) :
      (Vertical.box (inside ((sides V n).union (inner U n)) (inner V n)) W).holds (pair t v) := by
    rcases b with g|(g|g)
    · exact .inl (.inr g)
    · exact .inl (.inl ⟨g,t.property⟩)
    exact .inr g
  let old : Vertical.Partial (Vertical.box (inside U V) d) T :=
    ⟨fun t b => p.val _ (convert t.1 t.2 b),fun a t b => p.nat a _ (convert t.1 t.2 b)⟩
  obtain ⟨l,m,g⟩ := w k old
  refine ⟨fun t => l (⟨t.1.val.2,t.1.property⟩,t.1.val.1,t.2),
    fun a t => m a (⟨t.1.val.2,t.1.property⟩,t.1.val.1,t.2),?_⟩
  intro j t b
  have c : (Vertical.box (inside U V) d).holds (⟨t.1.val.2,t.1.property⟩,t.1.val.1,t.2) := by
    rcases b with (b|b)|b
    · exact .inr (.inl b.1)
    · exact .inl b
    exact .inr (.inr b)
  exact g _ c

theorem Family.decode_inj {a b : PartialMap U E.hoend} (h : decode a = decode b) : a = b :=
  (encode_decode a).symm.trans ((congrArg encode h).trans (encode_decode b))

theorem NatMap.lift (h : ∀ a b n, Lifts (f.val a b) (frame u n)) : Lifts f.induce u := by
  intro a b e
  let s : Square f u :=
    ⟨Family.decode a,Family.decode b,fun p t g =>
      congrArg (fun w : F.Family (full (simplex _)) => w.val p (Arrow.ident _) trivial) (val_eq e t g)⟩
  obtain ⟨q,l,r⟩ := s.solve h
  refine ⟨q.encode,Family.decode_inj ?_,Family.decode_inj ?_⟩
  · apply Family.ext
    intro n p t g
    exact (congrArg (fun z => Family.val z p t (u t g)) q.decode_encode).trans (l p t g)
  apply Family.ext
  intro n p t g
  exact (congrArg (fun z => (f.on p).app (Family.val z p t g)) q.decode_encode).trans (r p t g)

theorem NatMap.kan (h : ∀ a b, KanFibration (f.val a b)) : KanFibration f.induce :=
  fun _ w => NatMap.lift (fun a b n => h a b _ (anodyne_frame n w))

theorem NatMap.trivial (h : ∀ a b, TrivialFibration (f.val a b)) : TrivialFibration f.induce :=
  fun _ => NatMap.lift (fun a b _ => h a b _)

end Bifunctor
end WeakUnits.Bar
