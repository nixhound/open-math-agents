import OMAStatements.S_mo_219455

-- Credit: @nixhound
open CategoryTheory Polynomial
universe u

/-- The common kernel of the integer-valued characters. -/
private def commonKernel (G : GrpCat.{u}) : Subgroup G where
  carrier := {x | ∀ h : G →* Multiplicative ℤ, h x = 1}
  one_mem' h := h.map_one
  mul_mem' hx hy h := by rw [map_mul, hx h, hy h, one_mul]
  inv_mem' hx h := by rw [map_inv, hx h, inv_one]

private def kernelFunctor : GrpCat.{u} ⥤ GrpCat.{u} where
  obj G := GrpCat.of (commonKernel G)
  map {G H} f := GrpCat.ofHom ((f.hom.comp (commonKernel G).subtype).codRestrict _
    (fun x h ↦ x.property (h.comp f.hom)))

private theorem nonidentity : ¬ Nonempty (kernelFunctor.{u} ≅ 𝟭 _) := by
  rintro ⟨e⟩
  let G := GrpCat.of (ULift.{u} (Multiplicative ℤ))
  let d : G ≃* Multiplicative ℤ := MulEquiv.ulift
  have : Subsingleton (commonKernel G) := ⟨fun x y ↦ Subtype.ext (d.injective
    ((x.property d.toMonoidHom).trans (y.property d.toMonoidHom).symm))⟩
  exact not_subsingleton G ((e.app G).groupIsoToMulEquiv.toEquiv.subsingleton_congr.mp this)

private noncomputable def onFinite (G : GrpCat.{u}) [Finite G] : G ≃* kernelFunctor.obj G :=
  (MulEquiv.ofBijective (commonKernel G).subtype ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, fun h ↦ by
    apply (pow_eq_one_iff_left (orderOf_pos x).ne').mp
    rw [← map_pow, pow_orderOf_eq_one, map_one]⟩, rfl⟩⟩).symm

/-- Substitution in both directions gives surjections of the two finite Galois groups. -/
private theorem reflected (f : ℚ[X]) : Nonempty ((f.comp (-X)).Gal ≃* f.Gal) := by
  have h : (-X : ℚ[X]).natDegree ≠ 0 := by simp
  refine ⟨MulEquiv.ofBijective _ ((Gal.restrictComp_surjective f _ h).bijective_of_nat_card_le ?_)⟩
  simpa only [comp_neg_X_comp_neg_X] using
    Nat.card_le_card_of_surjective _ (Gal.restrictComp_surjective (f.comp (-X)) _ h)

theorem OMA.solution : type_of% @OMA.S_mo_219455.main := by
  refine ⟨(aeval (-X : ℚ[X])).toLinearMap, kernelFunctor, nonidentity, ?_⟩
  intro f
  obtain ⟨e⟩ := reflected f
  exact ⟨e.trans (MulEquiv.ulift.symm.trans (onFinite (GrpCat.of (ULift f.Gal))))⟩
