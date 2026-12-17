module
public import WeakUnits.BasedLimit

@[expose] public section

/-! # Change of indexing category and relative lifting over a constant parameter -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

namespace Base
variable {A : Base P Z} {B : Base Q Z} {D : Base R Z}

structure Mor (A : Base P Z) (B : Base Q Z) where
  map : P.NatMap Q
  comm : ∀ {x n} (s : (P.obj x).obj n), (B.proj x).app ((map.val x).app s) = (A.proj x).app s

namespace Mor
variable (f : Mor A B)

def induce : Over.Hom A.limit B.limit where
  map :=
    { app := fun t => ⟨t.value,f.map.onLimit.app t.cone,fun p u =>
        (f.comm _).trans (t.constant p u)⟩
      natural := fun _ _ => rfl }
  base _ := rfl

theorem lifts {U V : Sub X} (u : Below U V)
    (h : Lifts f.map.onLimit u) : Lifts f.induce.map u := by
  intro a b e
  obtain ⟨q,l,r⟩ := h (a.post A.underlying) (b.post B.underlying)
    (congrArg (fun c => PartialMap.post c B.underlying) e)
  have equal {n} (t : X.obj n) (v : V.has t) :
      f.map.onLimit.app (q.val t v) = (b.val t v).cone := val_eq r t v
  have fill {n} (t : X.obj n) (v : V.has t) {m} (p : String J m) (s : Arrow m n) :
      (A.proj p.first).app ((q.val t v).val p s) = Z.act s (b.val t v).value :=
    (f.comm _).symm.trans ((congrArg (fun c : Cone Q (simplex n) => (B.proj p.first).app (Cone.val c p s))
      (equal t v)).trans ((b.val t v).constant p s))
  exact ⟨⟨fun t v => ⟨(b.val t v).value,q.val t v,fill t v⟩,
    fun g t v => Section.ext (congrArg (Section.value (A := B)) (b.natural g t v)) (q.natural g t v)⟩,
    PartialMap.ext fun t v => Section.ext (congrArg (Section.value (A := B)) (val_eq e t v)).symm (val_eq l t v),
    PartialMap.ext fun t v => Section.ext rfl (equal t v)⟩

theorem kan (h : ∀ a, KanFibration (f.map.val a)) : KanFibration f.induce.map :=
  fun u m => f.lifts u (f.map.kan h u m)

theorem trivial (h : ∀ a, TrivialFibration (f.map.val a)) : TrivialFibration f.induce.map :=
  fun u => f.lifts u (f.map.trivial h u)

end Mor

variable (A)

noncomputable def extend {H : J.Obj → Prop} (r : Reflect J H) :
    Over.Hom (A.reindex (Bar.forget J H)).limit A.limit where
  map :=
    { app := fun t => ⟨t.value,(r.extend P).app t.cone,fun p u =>
        (A.fixed (r.unit p.first) _).trans (t.constant (p.post r.reflector) u)⟩
      natural := fun _ _ => rfl }
  base _ := rfl

theorem final {H : J.Obj → Prop} (r : Reflect J H) :
    Over.Equiv (A.restrict (Bar.forget J H)) :=
  ⟨A.extend r,.symm (.step (A.homotopy r.compare)),
    .symm (.step ((A.reindex (Bar.forget J H)).homotopy r.compareAt))⟩

end Base
end Diagram
end WeakUnits.Bar
