module
public import WeakUnits.BoundaryUnion

@[expose] public section

/-! # Giving values on a boundary is giving two compatible values -/
namespace WeakUnits.Theta.GlobeFaces
open Site
variable {C : Cat} {S : Support C} {z w : C.Obj}

/-- A value on every nonactive map to w, including all its restrictions. -/
structure BoundaryValues (S : Support C) (w : C.Obj) (K : SetPre C) where
  val : ∀ {x} (f : C.hom x w), ¬ S.active f → K.obj x
  natural : ∀ {x y} (f : C.hom y w) (g : C.hom x y) h k,
    val (C.mul g f) k = K.res g (val f h)

def Matches (d : GlobeFaces S z w) {K : SetPre C} (p : Bool → K.obj z)
    (l : BoundaryValues S w K) := ∀ e, l.val (d.face e) (d.misses e) = p e

theorem BoundaryValues.ext {K : SetPre C} {a b : BoundaryValues S w K}
    (h : ∀ {x} (f : C.hom x w) k, a.val f k = b.val f k) : a = b := by
  cases a
  cases b
  cases funext fun x => funext fun f => funext (@h x f)
  rfl

theorem values (d : GlobeFaces S z w) (K : SetPre C) (p : Bool → K.obj z)
    (h : ∀ {x} (f : C.hom x z), ¬ S.active f → K.res f (p false) = K.res f (p true)) :
    ∃ l : BoundaryValues S w K, d.Matches p l ∧ ∀ l', d.Matches p l' → l' = l := by
  let b (e) : NatMap (yo z) K := ⟨fun f => K.res f (p e),fun f g => (K.comp f g _).symm⟩
  obtain ⟨a,t,_⟩ := d.pushout b
    (NatMap.ext fun f => h f.val ((S.proper_iff _).mp f.property))
  let l : BoundaryValues S w K :=
    ⟨fun f k => a.app ⟨f,(S.proper_iff _).mpr k⟩,fun f g k _ =>
      a.natural g ⟨f,(S.proper_iff _).mpr k⟩⟩
  have ext (e) {x} (f : C.hom x z) (k) : l.val (C.mul f (d.face e)) k = K.res f (p e) :=
    congrArg (fun q : NatMap (yo z) K => NatMap.app q (x := x) f) (t e)
  refine ⟨l,?_,?_⟩
  · intro e
    have a' := ext e (C.unit _) ((S.proper_iff _).mp (d.belongs e _))
    exact (congrArg (fun t : (S.proper w).asPre.obj z => a.app t)
      (Subtype.ext (C.left (d.face e)).symm)).trans (a'.trans (K.ident _))
  intro r g
  have point {x} (f : C.hom x w) (k) : r.val f k = l.val f k := by
    obtain ⟨e,u,rfl⟩ := d.cover f k
    rw [r.natural _ u (d.misses e),g,ext e u]
  exact BoundaryValues.ext point

end WeakUnits.Theta.GlobeFaces
