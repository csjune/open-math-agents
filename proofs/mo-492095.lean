import OMAStatements.S_mo_492095

open CategoryTheory OMA.S_mo_492095

private structure D where v : Fin 2

private instance : PartialOrder D where
  le a b := a = b
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h, hn⟩ => hn h.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_492095.main := by
  refine ⟨fun X Y f g h => PartOrd.ext fun x => ?_,
    fun X Y e he f => let ⟨x, hx⟩ := he (f PUnit.unit);
      ⟨PartOrd.ofHom (OrderHom.const PUnit x), PartOrd.ext fun _ => hx⟩, ?_⟩
  · exact congrArg (fun k : PartOrd.of PUnit ⟶ Y => k PUnit.unit)
      (h (PartOrd.of PUnit) rfl (PartOrd.ofHom (OrderHom.const PUnit x)))
  · rintro ⟨J, _, F, c, hF, ⟨hc⟩, ⟨e⟩⟩
    let c' : Limits.Cocone F :=
      { pt := PartOrd.of D
        ι :=
          { app := fun j => PartOrd.ofHom
              ⟨fun x => ⟨e.hom (c.ι.app j x)⟩, fun x y _ =>
                have : Subsingleton (F.obj j) := hF j ▸ inferInstance
                congrArg (fun z => D.mk (e.hom (c.ι.app j z))) (Subsingleton.elim x y)⟩
            naturality := fun {_ _} u => PartOrd.ext fun x =>
              congrArg (fun k : F.obj _ ⟶ c.pt => D.mk (e.hom (k x))) (c.w u) } }
    let m : c.pt ⟶ PartOrd.of D := hc.desc c'
    let ι : PartOrd.of D ⟶ PartOrd.of (Fin 2) := PartOrd.ofHom ⟨D.v, fun _ _ h => h ▸ le_rfl⟩
    have hm : m ≫ ι = e.hom := hc.hom_ext fun j => PartOrd.ext fun x =>
      congrArg (fun k : F.obj j ⟶ PartOrd.of D => (k x).v) (hc.fac c' j)
    have h01 : m (e.inv 0) = m (e.inv 1) :=
      m.hom.monotone (e.inv.hom.monotone (by decide : (0 : Fin 2) ≤ 1))
    have hval (a : Fin 2) : (m (e.inv a)).v = a :=
      (congrArg (fun k : c.pt ⟶ PartOrd.of (Fin 2) => k (e.inv a)) hm).trans
        (PartOrd.hom_inv_apply e a)
    exact absurd (by rw [← hval 0, ← hval 1, h01] : (0 : Fin 2) = 1) (by decide)
