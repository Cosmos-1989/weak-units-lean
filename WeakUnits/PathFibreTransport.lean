module
public import WeakUnits.NestedPaths
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # Strict functoriality of the comparison fibre under commuting squares -/

namespace WeakUnits.Theta.Indexed.PathSquare
open Pasting Pasting.Arc
noncomputable section
variable {X Y U V : Simp} {p : Map X Y} {q : Map U V}
    {e : Fin 2 → X.obj 0} {l : Fin 2 → U.obj 0} {g : Y.obj 1} {d : V.obj 1}

def act (f : Map X U) (s : Map Y V) (h : p.thenMap s = f.thenMap q)
    (w : ∀ i, f.app (e i) = l i) (k : s.app g = d) :
    Map (Extensions p e g) (Extensions q l d) where
  app t := ⟨t.val.thenMap f,by
    intro m a r
    obtain ⟨u,v⟩ := t.property a r
    constructor
    · intro b
      have y : (border e).post f = border l := (endpoints f e).trans (congrArg border (funext w))
      exact (congrArg f.app (u b)).trans (val_eq y a b)
    have j := congrArg (fun z : Map X V => z.app (t.val.app (a,r))) h
    exact j.symm.trans ((congrArg s.app v).trans
      ((s.natural a g).trans (congrArg (V.act a) k)))⟩
  natural _ _ := rfl

def iso (i : SimpIso X U) (j : SimpIso Y V) (h : p.thenMap j.to = i.to.thenMap q)
    (w : ∀ b, i.to.app (e b) = l b) (k : j.to.app g = d) :
    SimpIso (Extensions p e g) (Extensions q l d) where
  to := act i.to j.to h w k
  inv := act i.inv j.inv (Map.ext fun t => by
    have y := congrArg (fun z : Map X V => z.app (i.inv.app t)) h
    exact (congrArg j.inv.app (congrArg q.app (i.right t)).symm).trans
      ((congrArg j.inv.app y.symm).trans (j.left _)))
    (fun b => (congrArg i.inv.app (w b).symm).trans (i.left _))
    ((congrArg j.inv.app k.symm).trans (j.left _))
  left _ := Subtype.ext (Map.ext fun _ => i.left _)
  right _ := Subtype.ext (Map.ext fun _ => i.right _)

end
end WeakUnits.Theta.Indexed.PathSquare
