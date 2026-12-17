module
public import WeakUnits.StrictMaps

@[expose] public section

/-!
# Functorial resolution

To map the lower three stages, send a generator to the generator whose
label is its image. At the last stage commutation with evaluation forces
the map on each fibre. Keeping the boundary map together with the map
of fibres makes the naturality equations compare actual strict maps.
-/
namespace WeakUnits.Cells
universe u
variable {B C D E : Type u} {d : Nat} {S : Signature B d}
    {T : Signature C d} {U : Signature D d} {V : Signature E d}

namespace Step
variable {X : Layer S} {Y : Layer T} {Z : Layer U} {W : Layer V}

abbrev Bundle (X : Layer S) (Y : Layer T) := Σ f : FaceMap S T, Step f X Y

def pack {f : FaceMap S T} (a : Step f X Y) : Bundle X Y := ⟨f,a⟩
def follow (p : Bundle X Y) (q : Bundle Y Z) : Bundle X Z := (p.2.seq q.2).pack
def nextMap (p : Bundle X Y) := p.2.next

theorem unpack {f : FaceMap S T} {p q : Step f X Y} (h : p.pack = q.pack) : p = q :=
  eq_of_heq (Sigma.mk.inj h).2

theorem evaluate {f : FaceMap S T} {g : FaceMap U V} {p : FaceMap S U} {q : FaceMap T V}
    (a : Step g Z W) (h : p.seq g = f.seq q) :
    ∃ b : Step f (p.pull Z) (q.pull W),
      (b.seq (q.finish W).toStep).pack = ((p.finish Z).toStep.seq a).pack := by
  let t := (p.finish Z).toStep.seq a
  have retarget (l : FaceMap S V) (e : p.seq g = l) :
      ∃ c : Step l (p.pull Z) W, c.pack = t.pack := by
    subst l
    exact ⟨t,rfl⟩
  obtain ⟨c,hc⟩ := retarget _ h
  exact ⟨⟨c.val,c.mult⟩,hc⟩

end Step

namespace FreeMap
open Step
variable {f : FaceMap S T} {g : FaceMap U V} {p : FaceMap S U} {q : FaceMap T V}
    {Z : Layer U} {W : Layer V}

def Atom (p : FaceMap S U) (Z : Layer U) (a) (x : (p.generate Z).src.X a) : Prop :=
  ∃ y, p.symbol Z a y = x

def OnSymbols (b : Step f (p.generate Z).src (q.generate W).src) : Prop :=
  ∀ a x, Atom p Z a x → Atom q W (f.map a) (b.val a x)

theorem extension_exists (a : Step g Z W) (h : p.seq g = f.seq q) :
    ∃ b : Step f (p.generate Z).src (q.generate W).src, OnSymbols b ∧
      (b.seq (q.generate W).toStep).pack = ((p.generate Z).toStep.seq a).pack := by
  obtain ⟨c,hc⟩ := Step.evaluate a h
  let l := fun x y => q.symbol W (f.map x) (c.val x y)
  let tgt := f.pull (q.generate W).src
  let b : Step f (p.generate Z).src (q.generate W).src :=
    ⟨extension tgt (G := (p.pull Z).X) l,(free_extension tgt (G := (p.pull Z).X) l).1⟩
  refine ⟨b,?_,?_⟩
  · rintro x _ ⟨y,rfl⟩
    exact ⟨_,rfl⟩
  · have e : b.seq (q.generate W).toStep =
        ((⟨(p.generate Z).val,(p.generate Z).mult⟩ :
          Step (FaceMap.ident S) (p.generate Z).src (p.pull Z)).seq c).seq (q.finish W).toStep := by
      apply Step.ext
      intro x y
      induction y using Quotient.inductionOn with
      | _ t =>
        induction t with
        | gen => rfl
        | mul r s t ih jh =>
          let k := b.seq (q.generate W).toStep
          let m := ((⟨(p.generate Z).val,(p.generate Z).mult⟩ :
            Step (FaceMap.ident S) (p.generate Z).src (p.pull Z)).seq c).seq (q.finish W).toStep
          exact (k.mult r (Quotient.mk _ s) (Quotient.mk _ t)).trans
            ((congr (congrArg _ ih) jh).trans (m.mult r (Quotient.mk _ s) (Quotient.mk _ t)).symm)
    rw [e]
    let v : Step (FaceMap.ident S) (p.generate Z).src (p.pull Z) :=
      ⟨(p.generate Z).val,(p.generate Z).mult⟩
    exact congrArg (follow v.pack) hc

theorem unique {b c : Step f (p.generate Z).src (q.generate W).src}
    (hb : OnSymbols b) (hc : OnSymbols c)
    (e : (b.seq (q.generate W).toStep).pack = (c.seq (q.generate W).toStep).pack) :
    b = c := by
  let l := fun a x => b.val a (p.symbol Z a x)
  have u := (free_extension (f.pull (q.generate W).src) (G := (p.pull Z).X) l).2.2
  have gen (a x) : c.val a (p.symbol Z a x) = l a x := by
    obtain ⟨y,hy⟩ := hb a _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := hc a _ ⟨x,rfl⟩
    have ev : (q.generate W).val _ (b.val a (p.symbol Z a x)) =
        (q.generate W).val _ (c.val a (p.symbol Z a x)) :=
      congrArg (fun t => t.val a (p.symbol Z a x)) (unpack e)
    rw [← hy,← hz] at ev
    change y = z at ev
    exact hz.symm.trans ((congrArg (q.symbol W _) ev.symm).trans hy)
  have eq := (u b.val b.mult (fun _ _ => rfl)).trans (u c.val c.mult gen).symm
  exact Step.ext (fun a x => congrFun (congrFun eq a) x)

theorem top_unique {b c : Step f (p.finish Z).src (q.finish W).src}
    (e : (b.seq (q.finish W).toStep).pack = (c.seq (q.finish W).toStep).pack) :
    b = c := by
  apply Step.ext
  intro a x
  exact congrArg (fun t => t.val a x) (unpack e)

end FreeMap

namespace StrictMap
open Step FreeMap
variable {A B C : Four.{u}}

theorem ext {a b : StrictMap A B} (e₀ : a.obj = b.obj)
    (e₁ : a.one.pack = b.one.pack) (e₂ : a.two.pack = b.two.pack)
    (e₃ : a.three.pack = b.three.pack) (e₄ : a.four.pack = b.four.pack) : a = b := by
  cases a
  cases b
  dsimp only at *
  cases e₀
  cases unpack e₁
  cases unpack e₂
  cases unpack e₃
  cases unpack e₄
  rfl

abbrev Src (A : Four) := (resolve A).source

def Symbols (b : StrictMap (Src A) (Src B)) : Prop :=
  OnSymbols (p := sameObjects A) (q := sameObjects B) (Z := A.one) (W := B.one) b.one ∧
  OnSymbols (p := (resolve A).p.next) (q := (resolve B).p.next)
    (Z := A.two) (W := B.two) b.two ∧
  OnSymbols (p := (resolve A).q.next) (q := (resolve B).q.next)
    (Z := A.three) (W := B.three) b.three

theorem exists_map (a : StrictMap A B) :
    ∃ b : StrictMap (Src A) (Src B), Symbols b ∧
      b.seq (projection (resolve B)) = (projection (resolve A)).seq a := by
  obtain ⟨b₁,h₁,e₁⟩ := extension_exists (p := sameObjects A) (q := sameObjects B)
    (f := (onObjects a.obj).next) a.one rfl
  obtain ⟨b₂,h₂,e₂⟩ := extension_exists (p := (resolve A).p.next) (q := (resolve B).p.next)
    (f := b₁.next) a.two (congrArg nextMap e₁.symm)
  obtain ⟨b₃,h₃,e₃⟩ := extension_exists (p := (resolve A).q.next) (q := (resolve B).q.next)
    (f := b₂.next) a.three (congrArg nextMap e₂.symm)
  obtain ⟨b₄,e₄⟩ := Step.evaluate (p := (resolve A).r.next) (q := (resolve B).r.next)
    (f := b₃.next) a.four (congrArg nextMap e₃.symm)
  exact ⟨⟨a.obj,b₁,b₂,b₃,b₄⟩,⟨h₁,h₂,h₃⟩,ext rfl e₁ e₂ e₃ e₄⟩

noncomputable def replacement (a : StrictMap A B) : StrictMap (Src A) (Src B) :=
  Classical.choose (exists_map a)

theorem natural (a : StrictMap A B) :
    (replacement a).seq (projection (resolve B)) = (projection (resolve A)).seq a :=
  (Classical.choose_spec (exists_map a)).2

theorem symbolic (a : StrictMap A B) : Symbols (replacement a) :=
  (Classical.choose_spec (exists_map a)).1

theorem unique_map {b c : StrictMap (Src A) (Src B)} (hb : Symbols b) (hc : Symbols c)
    (e : b.seq (projection (resolve B)) = c.seq (projection (resolve B))) : b = c := by
  have eo : b.obj = c.obj := congrArg (@StrictMap.obj (Src A) B) e
  have e₁ := congrArg (fun a => a.one.pack) e
  have e₂ := congrArg (fun a => a.two.pack) e
  have e₃ := congrArg (fun a => a.three.pack) e
  have e₄ := congrArg (fun a => a.four.pack) e
  cases b
  cases c
  dsimp only [Symbols,seq] at *
  cases eo
  cases FreeMap.unique hb.1 hc.1 e₁
  cases FreeMap.unique hb.2.1 hc.2.1 e₂
  cases FreeMap.unique hb.2.2 hc.2.2 e₃
  cases top_unique (p := (resolve A).r.next) (q := (resolve B).r.next)
    (Z := A.four) (W := B.four) e₄
  rfl

theorem replacement_id (A : Four) : replacement (ident A) = ident (resolve A).source := by
  apply unique_map (c := ident (Src A)) (symbolic (ident A)) ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩
  exact natural (ident A)

theorem replacement_seq (a : StrictMap A B) (b : StrictMap B C) :
    replacement (a.seq b) = (replacement a).seq (replacement b) := by
  obtain ⟨f,g,h⟩ := symbolic a
  obtain ⟨i,j,k⟩ := symbolic b
  apply unique_map (c := (replacement a).seq (replacement b)) (symbolic (a.seq b))
    ⟨fun _ _ e => i _ _ (f _ _ e),fun _ _ e => j _ _ (g _ _ e),fun _ _ e => k _ _ (h _ _ e)⟩
  have p := congrArg (fun l => l.seq b) (natural a).symm
  have q := congrArg (fun r => (replacement a).seq r) (natural b).symm
  exact (natural (a.seq b)).trans (p.trans q)

end StrictMap
end WeakUnits.Cells
