module
public import WeakUnits.RelativePathLifting

@[expose] public section

/-! # The inverse image of a strong deformation retract under a Kan fibration -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

def preimage (p : Hom T Q) (U : Sub Q.space) : Sub T.space where
  has x := U.has (p.map.app x)
  stable u x k := (p.map.natural u x).symm ▸ U.stable u k

theorem preimage_equiv {p : Hom T Q} (k : KanFibration p.map)
    {U : Sub Q.space} {d : Hom Q Q} (s : Rel U (ident Q) d)
    (land : ∀ {n} (x : Q.space.obj n), U.has (d.map.app x))
    (i : Hom D T) (one : ∀ n, Function.Injective (i.map.app (m := n)))
    (img : ∀ {n} (x : T.space.obj n), (preimage p U).has x ↔ i.map.range.has x) :
    Equiv i := by
  have lift := (Rel.lifts k (s.pre p (V := preimage p U) (fun _ h => h))).1
  obtain ⟨r,e,w,z⟩ := lift (ident T) rfl
  have choose {n} (x : T.space.obj n) : ∃ y, i.map.app y = r.map.app x := by
    apply (img _).mp
    change U.has ((r.seq p).map.app x)
    rw [e]
    exact land _
  let f : Hom T D :=
    ⟨⟨fun x => (choose x).choose,fun u x => one _ ((choose _).choose_spec.trans
      ((r.map.natural u x).trans ((congrArg (T.space.act u) (choose x).choose_spec.symm).trans
        (i.map.natural u _).symm)))⟩,
    fun x => (i.base _).symm.trans
      ((congrArg T.proj.app (choose x).choose_spec).trans (r.base x))⟩
  exact ⟨f,.of_eq (Hom.ext fun x => one _ ((choose _).choose_spec.trans
    (w _ ((img _).mpr ⟨x,rfl⟩)))),(Zigzag.of_eq (show f.seq i = r from
      Hom.ext fun x => (choose x).choose_spec)).trans z.symm⟩

end Over
end WeakUnits.Pasting
