module
public import WeakUnits.PositiveSpaces

@[expose] public section

/-! # Change of base along the inclusion of the selected positive diagrams -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

open Pasting (Simp Map PartialMap TrivialFibration)
variable {W : Wide C} {K : SetPre C} {T : Pre C}

namespace Selection
variable (A : Selection W K) (q : Transform T K.const)

def above (x : C.Obj) : Simp where
  obj m := {t : (T.obj x).obj m // A.has ((q.val x).app t)}
  act b t := ⟨(T.obj x).act b t.val, by rw [(q.val x).natural]; exact t.property⟩
  ident t := Subtype.ext ((T.obj x).ident t.val)
  comp b c t := Subtype.ext ((T.obj x).comp b c t.val)

def aboveMap (f : C.hom x y) (u : W.has f) : Map (A.above q y) (A.above q x) where
  app t := ⟨(T.act f).app t.val, by rw [q.natural]; exact A.res f u _ t.property⟩
  natural b t := Subtype.ext ((T.act f).natural b t.val)

def preimage : Space W where
  obj := A.above q
  act := A.aboveMap q
  ident t := Subtype.ext (T.ident t.val)
  comp f g _ _ t := Subtype.ext (T.comp f g t.val)

def fst : Mor (A.preimage q) (restrict W T) where
  val _ := ⟨fun t => t.val,fun _ _ => rfl⟩
  natural _ _ _ := rfl

def snd : Mor (A.preimage q) A.discrete where
  val x := ⟨fun t => ⟨(q.val x).app t.val,t.property⟩,
    fun b t => Subtype.ext ((q.val x).natural b t.val)⟩
  natural f _ t := Subtype.ext (q.natural f t.val)

theorem square : (A.fst q).seq (arrow W q) = (A.snd q).seq A.inclusion :=
  Mor.ext fun _ _ _ => rfl

/-- The first projection is a mono. A map into the ambient space
factors through it just when all its projected diagrams are selected. -/
theorem criterion {P : Space W} (a : Mor P (restrict W T)) :
    (∃ b : Mor P (A.preimage q), b.seq (A.fst q) = a) ↔
      ∀ x n (t : (P.obj x).obj n), A.has ((q.val x).app ((a.val x).app t)) := by
  constructor
  · rintro ⟨b,rfl⟩ x n t
    exact ((b.val x).app t).property
  intro h
  exact ⟨⟨fun x => ⟨fun t => ⟨(a.val x).app t,h x _ t⟩,
    fun b t => Subtype.ext ((a.val x).natural b t)⟩,
    fun f u t => Subtype.ext (a.natural f u t)⟩,Mor.ext fun _ _ _ => rfl⟩

theorem mono {P : Space W} {a b : Mor P (A.preimage q)}
    (h : a.seq (A.fst q) = b.seq (A.fst q)) : a = b :=
  Mor.ext fun x _ t => Subtype.ext (congrArg (fun j => (Mor.val j x).app t) h)

theorem trivial (x : C.Obj) (p : TrivialFibration (q.val x)) :
    TrivialFibration ((A.snd q).val x) := by
  intro Z U V u a b h
  obtain ⟨d,da,db⟩ := p u (a.post ((A.fst q).val x)) (b.post (A.inclusion.val x))
    (congrArg (fun v => Pasting.PartialMap.post v (A.inclusion.val x)) h)
  have e {n} (z : Z.obj n) (v : V.has z) :
      (q.val x).app (d.val z v) = (b.val z v).val :=
    congrArg (fun j => PartialMap.val j z v) db
  refine ⟨⟨fun z v => ⟨d.val z v,by rw [e]; exact (b.val z v).property⟩,
      fun f z v => Subtype.ext (d.natural f z v)⟩,
    PartialMap.ext fun z v => Subtype.ext ?_,PartialMap.ext fun z v => Subtype.ext (e z v)⟩
  exact congrArg (fun j => PartialMap.val j z v) da

end Selection
end Positive
end WeakUnits.Theta
