import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial TrivSqZeroExt

private noncomputable def derivation_to_triv_sq_zero_ext_ring_hom_reduced_basis_valuation {K L : Type} [Field K] [Field L] [Algebra K L]
    (a : Derivation ℤ K K) : K →+* TrivSqZeroExt L L where
  toFun c := inl (algebraMap K L c) + inr (algebraMap K L (a c))
  map_one' := by ext <;> simp
  map_mul' c d := by
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero,
        zero_add, smul_eq_mul, op_smul_eq_mul, Derivation.leibniz, map_add, map_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' c d := by ext <;> simp [Algebra.smul_def]

private theorem eval2_fst_of_derivation_hom {K L : Type} [Field K] [Field L] [Algebra K L]
    (a : Derivation ℤ K K) (x y : L) (p : K[X]) :
    (p.eval₂ (derivation_to_triv_sq_zero_ext_ring_hom_reduced_basis_valuation (L := L) a) (inl x + inr y)).fst = aeval x p := by
  induction p using Polynomial.induction_on with
  | C c => simp [derivation_to_triv_sq_zero_ext_ring_hom_reduced_basis_valuation]
  | add p q hp hq => rw [eval₂_add, fst_add, hp, hq, map_add]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X, fst_mul, h, fst_add, fst_inl, fst_inr,
      add_zero, map_mul _ (C c * X ^ n) X, aeval_X]

theorem derivation_extension_transcendental_asserted : derivation_extension_transcendental_alias := by
  intro K L _ _ _ x hx hadj a y
  let ψ : K[X] →+* TrivSqZeroExt L L := eval₂RingHom (derivation_to_triv_sq_zero_ext_ring_hom_reduced_basis_valuation a) (inl x + inr y)
  have hψ : ∀ p, (ψ p).fst = aeval x p := eval2_fst_of_derivation_hom a x y
  have hunit : ∀ p : nonZeroDivisors K[X], IsUnit (ψ p) := by
    intro ⟨p, hp⟩
    rw [isUnit_iff_isUnit_fst, hψ, isUnit_iff_ne_zero]
    exact fun h0 => hx ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, h0⟩
  let σ : RatFunc K →+* TrivSqZeroExt L L :=
    IsLocalization.lift (M := nonZeroDivisors K[X]) hunit
  let E : RatFunc K ≃ₐ[K] L := (RatFunc.algEquivOfTranscendental x hx).trans
    ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)
  have hE : ∀ p : K[X], E (algebraMap K[X] (RatFunc K) p) = aeval x p := by
    intro p
    simp [E]
  have hσ : ∀ u, (σ u).fst = E u := by
    have : (TrivSqZeroExt.fstHom L L L).toRingHom.comp σ = E.toRingHom :=
      IsLocalization.ringHom_ext (nonZeroDivisors K[X]) <| RingHom.ext fun p => by
        simp [σ, IsLocalization.lift_eq, hψ, hE]
    exact fun u => congrArg (fun f : RatFunc K →+* L => f u) this
  let D : L →+ L :=
    { toFun := fun z => (σ (E.symm z)).snd
      map_zero' := by simp
      map_add' := fun z w => by simp }
  refine ⟨Derivation.mk' D.toIntLinearMap fun z w => ?_, fun c => ?_, ?_⟩
  · change (σ (E.symm (z * w))).snd = z • (σ (E.symm w)).snd + w • (σ (E.symm z)).snd
    rw [map_mul, map_mul, snd_mul, hσ, hσ, op_smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [AlgEquiv.apply_symm_apply]
    ring
  · change (σ (E.symm (algebraMap K L c))).snd = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
      IsLocalization.lift_eq]
    simp [ψ, derivation_to_triv_sq_zero_ext_ring_hom_reduced_basis_valuation, Algebra.algebraMap_eq_smul_one]
  · change (σ (E.symm x)).snd = y
    have : E.symm x = algebraMap K[X] (RatFunc K) X := by
      rw [AlgEquiv.symm_apply_eq, hE, aeval_X]
    rw [this, IsLocalization.lift_eq]
    simp [ψ, derivation_to_triv_sq_zero_ext_ring_hom_reduced_basis_valuation]

end bounded_height_framework.reduced_basis_valuation
