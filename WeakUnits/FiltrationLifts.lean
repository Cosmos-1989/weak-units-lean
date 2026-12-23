module
public import WeakUnits.VariableParameter
public import WeakUnits.FactorFiltration
public import WeakUnits.LabelSpace

@[expose] public section

/-! # Relative parameter extension through every stage of a filtration -/
namespace WeakUnits.Theta.Site

variable {C : Cat} {P X Y : SetPre C} {A B E : Part P} {W : Type} {I : Relative.Order W}

namespace Filtration
open Pasting (PartialMap Simp Sub Map KanFibration)
open Pasting.Fillers (Acyclic inc wall)
variable {K L : Simp} {U : Sub K} {T : Pre C} (F : Filtration A B I)

abbrev Local (l : PartialMap U (space B T)) :=
  ∀ w (s : PartialMap (Pasting.full K) (space (F.boundary w) T)),
    l.post (select T (Below.trans (F.attach w) (F.inside w))) = s.restr (inc U) →
    Acyclic (Pasting.Fillers.space (select T (F.attach w))
      (l.post (select T (F.inside w))) s)

/-- Uses the Kan property on the individual pieces. The lower-factor data
    may vary along the entire parameter object at a successor stage. -/
theorem relative (k : InjectiveFibrant T) (l : PartialMap U (space B T))
    (r : PartialMap (Pasting.full K) (space A T))
    (e : l.post (select T F.initial) = r.restr (inc U)) (h : F.Local l) :
    Acyclic (Pasting.Fillers.space (select T F.initial) l r) := by
  refine Pasting.Fillers.acyclic e ?_
  intro L W a d
  let f := test T (inc (wall W U))
  let z := Label.unpack (Pasting.Fillers.large L r)
  let b := Label.unpack a
  have start : z.post f = b.restr F.initial :=
    Label.ext fun s g => Pasting.PartialMap.ext fun t u => Label.at_eq (d.2 t u).symm s g
  have step (w) (u : Label (F.boundary w) (power T (Pasting.full (times L K))))
      (v : u.post f = b.restr (Below.trans (F.attach w) (F.inside w))) :
      ∃ s : Label (F.piece w) (power T (Pasting.full (times L K))),
        s.restr (F.attach w) = u ∧ s.post f = b.restr (F.inside w) := by
    obtain ⟨q,old,base⟩ := Pasting.Fillers.FixedMaps.varying
      (l := l.post (select T (F.inside w))) (select_fib k (F.attach w)) (h w)
      (a.post (select T (F.inside w))) u.pack
      (fun t s g => congrArg (select T (F.inside w)).app (d.1 t s g))
      (congrArg Label.pack v.symm)
    exact ⟨Label.unpack q,congrArg Label.unpack base,congrArg Label.unpack old⟩
  obtain ⟨s,old,over⟩ := F.lift f z b start step
  exact ⟨s.pack,congrArg Label.pack over,fun t => Pasting.val_eq (congrArg Label.pack old) t trivial⟩

end Filtration

end WeakUnits.Theta.Site
