module
public import WeakUnits.PrePullback
public import WeakUnits.PowerLevels
public import WeakUnits.CoskeletalLabels

@[expose] public section

/-! # Pullback and skeleton coordinates with arbitrary vertical parameters -/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Sub PartialMap)
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {x y z : C.Obj} {X Y Z : Pre C} {R : SetPre C}
    {P : Simp} {U : Sub P}

namespace pullback
variable {A : Part R} {a : Transform X Z} {b : Transform Y Z}

theorem projects (p : Label A (power (pullback a b) U)) :
    (p.post ((fst a b).power U)).post (a.power U) =
      (p.post ((snd a b).power U)).post (b.power U) :=
  Label.ext fun s h => PartialMap.ext fun t k => Pair.agree (PartialMap.val (p.val s h) t k)

theorem distinguish {p q : Label A (power (pullback a b) U)}
    (l : p.post ((fst a b).power U) = q.post ((fst a b).power U))
    (r : p.post ((snd a b).power U) = q.post ((snd a b).power U)) : p = q :=
  Label.ext fun s h => PartialMap.ext fun t k => Pair.ext
    (congrArg (fun v => PartialMap.val v t k) (Label.at_eq l s h))
    (congrArg (fun v => PartialMap.val v t k) (Label.at_eq r s h))

def pack (p : Label A (power X U)) (q : Label A (power Y U))
    (h : p.post (a.power U) = q.post (b.power U)) : Label A (power (pullback a b) U) where
  val s l :=
    { val := fun t k => ⟨PartialMap.val (p.val s l) t k,PartialMap.val (q.val s l) t k,
        congrArg (fun v => PartialMap.val v t k) (Label.at_eq h s l)⟩
      natural := fun u t k => Pair.ext (PartialMap.natural (p.val s l) u t k)
        (PartialMap.natural (q.val s l) u t k) }
  natural f s l := PartialMap.ext fun t k => Pair.ext
    (congrArg (fun v => PartialMap.val v t k) (p.natural f s l))
    (congrArg (fun v => PartialMap.val v t k) (q.natural f s l))

end pullback

variable {A : Part (yo (C := C) z)}

namespace Height
variable (d : Height S)

noncomputable def inflate (p : Label (A.inter (d.sk z)) (power X U)) :
    Label A (power (d.right X) U) :=
  Label.fromParams (fun t k => d.expand (p.atParam t k))
    (fun u t k => congrArg d.expand (p.param_natural u t k))

theorem inflate_unit (p : Label A (power X U)) :
    d.inflate (p.restr (A.fst (d.sk z))) = p.post ((d.unit X).power U) :=
  Label.param_ext fun t k => d.expand_restr (p.atParam t k)

theorem inflate_map (p : Label (A.inter (d.sk z)) (power X U)) (a : Transform X Y) :
    d.inflate (p.post (a.power U)) = (d.inflate p).post ((d.map a).power U) := rfl

end Height

namespace Basis
variable (b : Basis d H)

noncomputable def extract (b : Basis d H) (p : Label A (power (d.right X) U)) :
    Label (A.inter (d.sk z)) (power X U) := by
  refine Label.fromParams (fun t k => b.contract (K := X.level _) (p.atParam t k)) ?_
  intro m n u t k
  apply b.expand_inj
  refine (b.expand_contract (K := X.level m) _).trans ((p.param_natural u t k).trans ?_)
  exact congrArg (fun a => Label.post a ((d.right X).operator u))
    (b.expand_contract (K := X.level n) (p.atParam t k)).symm

include b
theorem inflate_extract (p : Label A (power (d.right X) U)) :
    d.inflate (b.extract p) = p :=
  Label.param_ext fun t k => b.expand_contract (K := X.level _) (p.atParam t k)

theorem inflate_inj : Function.Injective (d.inflate (A := A) (X := X) (U := U)) :=
  fun {_ _} e => Label.param_ext fun t k => b.expand_inj
    (congrArg (fun p => Label.atParam p t k) e)

end Basis
end WeakUnits.Theta
