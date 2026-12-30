module
public import WeakUnits.StrictCellProduct

@[expose] public section

/-! # Existence and uniqueness of strict maps to the fibre product -/
namespace WeakUnits.Cells.BaseChange
open Step (nextMap)
variable {A B C D : Four.{0}} {p : StrictMap A C} {q : StrictMap B C}

namespace Product
variable (P : Product p q)

theorem lift (a : StrictMap D A) (b : StrictMap D B) (h : a.seq p = b.seq q) :
    ∃ u : StrictMap D P.src, u.seq P.fst = a ∧ u.seq P.snd = b := by
  have t (x : D.O) := P.full (a.obj x) (b.obj x) (congrArg (fun c => c.obj x) h)
  let u := fun x => Classical.choose (t x)
  have e : (fun x => P.l (u x)) = a.obj := funext fun x => (Classical.choose_spec (t x)).1
  have v : (fun x => P.r (u x)) = b.obj := funext fun x => (Classical.choose_spec (t x)).2
  obtain ⟨i,l,r⟩ := P.one.lift (onObjects u).next a.one b.one
    (congrArg (fun c => (onObjects c).next) e) (congrArg (fun c => (onObjects c).next) v)
    (congrArg (fun c => c.one.pack) h)
  obtain ⟨j,m,s⟩ := P.two.lift i.next a.two b.two (congrArg nextMap l)
    (congrArg nextMap r) (congrArg (fun c => c.two.pack) h)
  obtain ⟨k,n,t⟩ := P.three.lift j.next a.three b.three (congrArg nextMap m)
    (congrArg nextMap s) (congrArg (fun c => c.three.pack) h)
  obtain ⟨z,o,w⟩ := P.four.lift k.next a.four b.four (congrArg nextMap n)
    (congrArg nextMap t) (congrArg (fun c => c.four.pack) h)
  exact ⟨⟨u,i,j,k,z⟩,StrictMap.ext e l m n o,StrictMap.ext v r s t w⟩

theorem unique {a b : StrictMap D P.src} (l : a.seq P.fst = b.seq P.fst)
    (r : a.seq P.snd = b.seq P.snd) : a = b := by
  have e : a.obj = b.obj := funext fun x => P.joint _ _ (congrArg (fun c => c.obj x) l)
    (congrArg (fun c => c.obj x) r)
  cases a
  cases b
  dsimp only at e
  cases e
  cases P.one.unique (congrArg (fun c => c.one.pack) l) (congrArg (fun c => c.one.pack) r)
  cases P.two.unique (congrArg (fun c => c.two.pack) l) (congrArg (fun c => c.two.pack) r)
  cases P.three.unique (congrArg (fun c => c.three.pack) l) (congrArg (fun c => c.three.pack) r)
  cases P.four.unique (congrArg (fun c => c.four.pack) l) (congrArg (fun c => c.four.pack) r)
  rfl

end Product
end WeakUnits.Cells.BaseChange
