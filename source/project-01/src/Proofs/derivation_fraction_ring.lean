module
public import Proofs.height_spectrum_wronskian

@[expose] public section

namespace valuation_height_bounds_3.derivation_fraction_ring_extension

open TrivSqZeroExt

variable {E A L : Type} [Field E] [CommRing A] [Algebra E A] [Field L] [Algebra A L]

private def derivation_to_ring_hom_trivial_ext (D : Derivation E A A) : A →+* TrivSqZeroExt L L where
  toFun a := inl (algebraMap A L a) + inr (algebraMap A L (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, map_mul, add_zero]
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_mul,
        Derivation.leibniz, smul_eq_mul, map_add, op_smul_eq_smul, zero_add, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_add, add_zero,
      zero_add]

private lemma derivation_ring_hom_fst (D : Derivation E A A) (a : A) :
    (derivation_to_ring_hom_trivial_ext (L := L) D a).fst = algebraMap A L a := by
  simp [derivation_to_ring_hom_trivial_ext]

private lemma derivation_ring_hom_snd (D : Derivation E A A) (a : A) :
    (derivation_to_ring_hom_trivial_ext (L := L) D a).snd = algebraMap A L (D a) := by
  simp only [derivation_to_ring_hom_trivial_ext, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
    snd_inr, zero_add]

variable [IsDomain A] [IsFractionRing A L]

private noncomputable def derivation_lift_to_fraction_ring (D : Derivation E A A) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := derivation_to_ring_hom_trivial_ext D) fun y ↦
    isUnit_iff_isUnit_fst.2 <| isUnit_iff_ne_zero.2 <| by
      rw [derivation_ring_hom_fst]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

private lemma derivation_lift_agrees_on_A (D : Derivation E A A) (a : A) :
    derivation_lift_to_fraction_ring (L := L) D (algebraMap A L a) = derivation_to_ring_hom_trivial_ext D a :=
  IsLocalization.lift_eq (M := nonZeroDivisors A) _ _

private lemma derivation_lift_fst_eq_id (D : Derivation E A A) (z : L) :
    (derivation_lift_to_fraction_ring D z).fst = z := by
  have : (fstHom L L L).toRingHom.comp (derivation_lift_to_fraction_ring D) = RingHom.id L :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) <| RingHom.ext fun a ↦ by
      simp [derivation_lift_agrees_on_A, derivation_ring_hom_fst]
  exact RingHom.congr_fun this z

variable [Algebra E L] [IsScalarTower E A L]

private noncomputable def derivation_on_fraction_ring_derivation_fraction_ring_extension (D : Derivation E A A) : Derivation E L L :=
  Derivation.mk'
    { toFun z := (derivation_lift_to_fraction_ring D z).snd
      map_add' x y := by simp
      map_smul' c z := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E A L, map_mul,
          derivation_lift_agrees_on_A, snd_mul, derivation_lift_fst_eq_id]
        simp [derivation_ring_hom_fst, derivation_ring_hom_snd, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply] }
    fun x y ↦ by simp [derivation_lift_fst_eq_id, add_comm, mul_comm]

theorem derivation_extends_to_fraction_ring_derivation_fraction_ring_extension_2 : derivation_extends_to_fraction_ring_derivation_fraction_ring_extension_3 := by
  intro E A L _ _ _ _ _ _ _ _ _ D
  refine ⟨derivation_on_fraction_ring_derivation_fraction_ring_extension D, fun a ↦ ?_⟩
  change (derivation_lift_to_fraction_ring D (algebraMap A L a)).snd = _
  rw [derivation_lift_agrees_on_A, derivation_ring_hom_snd]

end valuation_height_bounds_3.derivation_fraction_ring_extension
