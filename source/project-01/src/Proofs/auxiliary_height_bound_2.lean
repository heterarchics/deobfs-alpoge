import Proofs.irreducibility_framework
import Proofs.height_reduction_main

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems
open MvPolynomial NumberField Module
open derivation_frame_existence (bounded_growth_embeddings size_bound_class)
open derivation_frame_existence.approximation_valuation_bounds (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds)

theorem auxiliary_data_implies_height_bound : auxiliary_data_spectral_sl2_analytic → height_bound_after_matrix_transformation := by
  intro o s N n d a b c₀ ha
  have lower_half_digit := o.matrix_substitution_polynomial
  have sh := o.height_bound_14
  obtain ⟨c₁, h1⟩ := o.h_bounded_degree_galois c₀
  obtain ⟨c₆, reduction_coordinate_height_dichotomy⟩ := o.growth_implies_bound.2 s N d
  obtain ⟨c₂, c₃, c₄, h_witness_38, h3⟩ := height_bounds_reduction.index_type_constructor lower_half_digit sh o.reduce_to_single_pivot o.h_invariance_props o.stable_form_prop o.unit_gl_preservation o.h_gl_entry_bound o.quotient_property o.growth_implies_bound ha b s N n d c₁
  have power_membership : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds fun X => (c₆ : ℝ) * X ^ c₆ := (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₆).mul (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth.pow c₆)
  have main_composite_result_height_bounds := (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₃).mul (power_membership.pow c₃)
  obtain ⟨c, hc⟩ := (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₂).mul ((power_membership.add (((((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const h_witness_38).mul (((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const 1).add main_composite_result_height_bounds).pow (c₁ * (N * N)))).mul
    ((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₄).mul (power_membership.pow c₄))).mul polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth).mul main_composite_result_height_bounds)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ M F H hM H1 hF hG ⟨L, _, _, _, g, hL, h_regulator_bound⟩
  obtain ⟨L', _, _, _, l_prime_exists, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hX
  have sum_type_cardinality_bound : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hX) H1
  have hS : ∀ α, size_bound_class ((M : ℝ) * |(discr K : ℝ)| * H) ((matrix_substitution_polynomial g.val (map (algebraMap K L) F)).coeff α) := fun α =>
    ⟨(h_regulator_bound α).1.imp fun _ k => ⟨k.1, k.2.1.trans l1, k.2.2⟩, fun ι => ((h_regulator_bound α).2 ι).trans l1⟩
  have hF' : support_bounded_by_degree_ideal_saturation_main_theorems d (map (algebraMap K L') F) := ((lower_half_digit s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.additive_map_vanishes_on_closure
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : matrix_substitution_polynomial g'.val (map (algebraMap K L') F) = map (algebraMap L L') (matrix_substitution_polynomial g.val (map (algebraMap K L) F)) := by
    rw [((lower_half_digit s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, w_height_bound, hT⟩ := (reduction_coordinate_height_dichotomy L' (matrix_substitution_polynomial g'.val (map (algebraMap K L') F)) _ (((lower_half_digit s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((lower_half_digit s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) w_height_bound) hF hG hT
  refine ⟨γ, fun α => height_bounds_reduction.mono (hγ α) (le_trans ?_ (hc _ hH).2)⟩
  have zero_not_in_domain_I := zero_le_one.trans hH
  have covering_property_fast_growing_bounds_algebraic := zero_le_one.trans hX
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at sum_type_cardinality_bound zero_not_in_domain_I ⊢
  generalize (M : ℝ) * |(discr K : ℝ)| = Y at sum_type_cardinality_bound covering_property_fast_growing_bounds_algebraic ⊢
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sum_type_cardinality_bound (by positivity)) (by positivity))) _) c₂.cast_nonneg

end ideal_saturation_main_theorems
