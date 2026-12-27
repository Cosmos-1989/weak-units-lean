module
public import WeakUnits.PairedStrictSpan
public import WeakUnits.CoherentMaps

@[expose] public section

/-! # Identity actions and truncations under surjective strict comparisons -/
namespace WeakUnits.Theta.Indexed
open Cells Cells.Native Cells.Native.FourNerve
noncomputable section
variable {U V W : Four.{0}} {f : StrictMap U V}

namespace CoversAll
variable (c : CoversAll f)

open FaceMap.Cover

def vertices (c : CoversAll f) : (FaceMap.ident initial).Cover (objects V.O) :=
  ⟨objects U.O,(onObjects f.obj).val,(onObjects f.obj).mult,fun _ => c.obj⟩
def p (c : CoversAll f) : c.vertices.next.Cover V.one :=
  ⟨U.one,f.one.val,f.one.mult,c.one⟩
def q (c : CoversAll f) : c.p.next.Cover V.two :=
  ⟨U.two,f.two.val,f.two.mult,c.two⟩
def r (c : CoversAll f) : c.q.next.Cover V.three :=
  ⟨U.three,f.three.val,f.three.mult,c.three⟩
def t (c : CoversAll f) : c.r.next.Cover V.four :=
  ⟨U.four,f.four.val,f.four.mult,fun w => (c.four w).2⟩

theorem detects₄ : c.t.Detects U.equal4 V.equal4 :=
  fun a _ _ => ⟨congrArg (f.four.val a),fun e => (c.four a).1 e⟩
theorem detects₃ : c.r.Detects U.rel3 V.rel3 := descend 3 rfl c.r c.t c.detects₄
theorem detects₂ : c.q.Detects U.rel2 V.rel2 := descend 2 rfl c.q c.r c.detects₃
theorem detects₁ : c.p.Detects U.rel1 V.rel1 := descend 1 rfl c.p c.q c.detects₂

include c

theorem unital : StrictMap.Unital f :=
  ⟨fun _ x e => (acts 0 rfl c.vertices c.p c.detects₁ x e).mp,
   fun _ x e => (acts 1 rfl c.p c.q c.detects₂ x e).mp,
   fun _ x e => (acts 2 rfl c.q c.r c.detects₃ x e).mp,
   fun _ x e => (acts 3 rfl c.r c.t c.detects₄ x e).mp⟩

theorem reflects {g : StrictMap W U} (h : StrictMap.Unital (g.seq f)) :
    StrictMap.Unital g :=
  ⟨fun a x e w => (acts 0 rfl c.vertices c.p c.detects₁ (g.obj x) (g.one.val _ e)).mpr
      (h.one a x e w),
   fun a x e w => (acts 1 rfl c.p c.q c.detects₂ (g.one.val _ x) (g.two.val _ e)).mpr
      (h.two a x e w),
   fun a x e w => (acts 2 rfl c.q c.r c.detects₃ (g.two.val _ x) (g.three.val _ e)).mpr
      (h.three a x e w),
   fun a x e w => (acts 3 rfl c.r c.t c.detects₄ (g.three.val _ x) (g.four.val _ e)).mpr
      (h.four a x e w)⟩

theorem coherent (k : Coherent V) : Coherent U where
  has := ⟨lift_units 0 rfl c.vertices c.p c.detects₁ k.has.1,
    lift_units 1 rfl c.p c.q c.detects₂ k.has.2.1,
    lift_units 2 rfl c.q c.r c.detects₃ k.has.2.2.1,
    lift_units 3 rfl c.r c.t c.detects₄ k.has.2.2.2⟩
  inTwo := (pull c.p c.q c.detects₂ k.two).paired
  inThree := (pull c.q c.r c.detects₃ k.three).paired
  inFour := (pull c.r c.t c.detects₄ k.top).paired

open StrictMap in
theorem weak (k : Coherent V) : StrictMap.Weak f :=
  ⟨OnFibre.of_surjective c.obj (k.one.lower.eqv _)
    (descend 0 rfl c.vertices c.p c.detects₁ PUnit.unit),
   fun a => OnFibre.of_surjective (c.one a) (k.two.lower.eqv _) (c.detects₁ a),
   fun a => OnFibre.of_surjective (c.two a) (k.three.lower.eqv _) (c.detects₂ a),
   fun a => OnFibre.of_surjective (c.three a) (k.top.lower.eqv _) (c.detects₃ a),
   c.four⟩

end CoversAll

end
end WeakUnits.Theta.Indexed
