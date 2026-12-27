module
public import WeakUnits.SiteIso
public import WeakUnits.FactorSubstitution

@[expose] public section

/-! # Changing the pure nerve by an isomorphism preserves the punctured nerve -/

namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Ordinary Bar
noncomputable section
variable {n : Nat} {P Q : SetPre (siteCat n)}
    (u : SetIso P Q) (p : Cell P)

def inverseChange : Ordinary.Fun (presentations (u.to.app p)) (presentations p) where
  obj i := ⟨_,i.high,i.nonglobe,u.inv.app i.label,
    (natural_total u.inv i.high i.label).symm.trans
      ((congrArg u.inv.app i.value).trans (u.left p))⟩
  map g := ⟨g.val,g.property.1,(u.inv.natural _ _).symm.trans
    (congrArg u.inv.app g.property.2)⟩
  one _ := rfl
  mul _ _ := rfl

def unchange : Bar.Change (seq (change u.to p) (inverseChange u p)) (Bar.ident _) where
  val i := ⟨_,(system n).active_id _,(P.ident _).trans (u.left i.label).symm⟩
  natural g := Subtype.ext (((siteCat n).right g.val).trans ((siteCat n).left g.val).symm)

def rechange : Bar.Change (seq (inverseChange u p) (change u.to p)) (Bar.ident _) where
  val i := ⟨_,(system n).active_id _,(Q.ident _).trans (u.right i.label).symm⟩
  natural g := Subtype.ext (((siteCat n).right g.val).trans ((siteCat n).left g.val).symm)

theorem contracts_iff : Nonempty (Contracts (presentations p)) ↔
    Nonempty (Contracts (presentations (u.to.app p))) :=
  ⟨fun ⟨s⟩ => ⟨s.retract _ _ (rechange u p)⟩,fun ⟨s⟩ => ⟨s.retract _ _ (unchange u p)⟩⟩

end
end WeakUnits.Theta.Positive.PureSite.Term
