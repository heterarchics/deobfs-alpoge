import Proofs.automorphic_function_character

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.theta_operator_algebra automorphic_transfer_framework.analytic_coordinate_subalgebra automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open theta_series_lie_algebra (at_5 real_cast_bound_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {χ χ' : vec_2 n ℚ} {φ φ' : vec_2 n ℂ → ℂ} {Γ : Subgroup (gl_int n)}

variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D) {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
include a property_N h₀
theorem lifted_char_poly_eval {q s M Λ} (fiber_norm_scaling : motivic_polynomial_invariant e q s) (lw : Lw e M Λ Γ) (m : ℕ) (h : automorphic_function_with_character D μ₀ χ φ)
    (law : ∀ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∀ δ ∈ Λ, theta_series_lie_algebra.fixes_low_vectors β ∧ almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ ∧ ∀ μ, ∀ μ' ∈ affine_set D μ₀, e.σ μ = map_submodule_by_linear β δ (e.σ μ') →
      φ μ = ((matrix_quadratic_form_bounds.den β.1 (e.σ μ').1).det * B.D.twisted_determinant (integer_cast_bound_at_level B.D δ) (e.σ μ').2 ^ q) ^ m * φ μ')
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ A : ℝ, ∃ C : ℝ, ∀ μ ∈ affine_set D μ₀, (∀ i j, |(at_5 (e.σ μ).1 i j).im| ≤ A) →
      ‖φ μ‖ ^ 2 * (imaginary_part_det (e.σ μ).1 * inner_product_of_Z_up B.D (e.σ μ).2 ^ q) ^ m ≤ C) (embed_to_r_vector : ∀ μ ∈ affine_set D μ₀, 0 < imaginary_part_det (e.σ μ).1 * inner_product_of_Z_up B.D (e.σ μ).2 ^ q) :
    ∃ f, modular_form_structure D μ₀ Γ (q * m) χ f ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → f F = φ μ / e2_matrix_product s (of F) ^ m := by
  obtain ⟨f, p⟩ := h.ho
  have inv_apply_2 : ∀ {b}, preserves_structure D μ₀ b → ∀ μ, μ = real_cast_bound_at_level b *ᵥ real_cast_bound_at_level b⁻¹ *ᵥ μ := fun h μ => by rw [mulVec_mulVec, (unitary_inverse_product h).2, one_mulVec]
  refine ⟨fun F => f F / e2_matrix_product s F ^ m, ⟨fun F ⟨μ, c⟩ => ((p μ F c).1.fun_div ((mv_polynomial_analytic s F).fun_pow m)
    (pow_ne_zero m (fiber_norm_scaling.ne μ F c))).analyticWithinAt, fun μ F c u d => ?_, fun γ hγ μ F c => ?_, fun t b μ F c => ?_, fun μ F c => ?_⟩,
    fun μ F c => congrArg (· / e2_matrix_product s (of F) ^ m) (p μ F c).2⟩
  · change f (of F * u :) / e2_matrix_product s (of F * u) ^ m * _ = f F / e2_matrix_product s (of F) ^ m
    rw [fiber_norm_scaling.wt, (p μ F c).2, (p μ (of F * u :) ⟨c.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans c.2.2⟩).2, mul_pow,
      ← pow_mul, div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ (pow_ne_zero _ d)]
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, c.2.1, Matrix.neg_mul]
  · obtain ⟨b, β, hβ, δ, hδ, ha, hr⟩ := lw γ hγ
    obtain ⟨fin_sum_inclusion, ia, l⟩ := law β hβ δ hδ
    have c' := apply_group_element_at_index (unitary_inverse_product b) c (inverse_action_preserves_mu_set property_N h₀ ⟨_, b⟩ c.1)
    have k := inv_apply_2 b μ
    generalize real_cast_bound_at_level (γ.1.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ μ = μ' at c' k
    rw [show real_cast_bound_at_level (γ.1.map (Int.cast : ℤ → ℝ)) = γ.1.map Int.cast from Matrix.ext fun _ _ => ofReal_intCast _] at c' k
    obtain ⟨y, z⟩ := fiber_norm_scaling.law μ F c γ β δ fin_sum_inclusion ia ha hr μ' c'.1 k
    have n0 := fiber_norm_scaling.ne μ F c
    change f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :) / e2_matrix_product s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) ^ m = f F / e2_matrix_product s (of F) ^ m
    rw [mul_assoc] at z
    rw [(p _ _ c').2, (p μ F c).2, l μ μ' c'.1 y, ← z, mul_pow (e2_matrix_product _ _), mul_comm (_ ^ m) (φ μ'),
      mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul (z ▸ n0)))]
  · change f ((1 + ad D.L ℂ t)ᵀ * of F :) / e2_matrix_product s ((1 + ad D.L ℂ t)ᵀ * of F) ^ m = _ * (f F / e2_matrix_product s (of F) ^ m)
    rw [fiber_norm_scaling.idx μ F c t b, (p μ F c).2, ← mul_div_assoc, ← h.fintype_index t b μ c.1,
      (p _ _ (apply_group_element_at_index (exponential_inverse_for_level_two b) c (((property_N n D μ₀ h₀).2.1 μ c.1).1 _ ((G D ℂ 2).neg_mem b)))).2]
  · obtain ⟨C, b⟩ := extract_witness_from_existential_bounded_field_degree_framework (∑ i, ∑ j, |(at_5 (e.σ μ).1 i j).im|)
    refine ⟨1 + C / (‖e2_matrix_product s (of F)‖ ^ 2 * (imaginary_part_det (e.σ μ).1 * inner_product_of_Z_up B.D (e.σ μ).2 ^ q)) ^ m, fun t ht => ?_⟩
    have c' := apply_group_element_at_index (unitary_inverse_product ht) c (inverse_action_preserves_mu_set property_N h₀ ⟨_, ht⟩ c.1)
    replace b := b _ c'.1 fun i j => (congrArg _ (congrFun (congrFun (imaginary_part_invariance e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2
      ((property_N n D μ₀ h₀).1 _ _ ht ht).2 c.1) i) j)).trans_le (trace_bound_entries (fun i j => abs_nonneg (at_5 (e.σ μ).1 i j).im) i j)
    have n0 := norm_pos_iff.2 (fiber_norm_scaling.ne _ _ c')
    have p0 := embed_to_r_vector _ c'.1
    rw [← fiber_norm_scaling.nm μ F c t ht _ c'.1 (inv_apply_2 ht μ)]
    refine for_rationals ?_
    change ‖f ((t.map ofReal)ᵀ * of F :) / e2_matrix_product s ((t.map ofReal)ᵀ * of F) ^ m‖ ^ 2 ≤ _
    rw [show f ((t.map ofReal)ᵀ * of F :) = _ from (p _ _ c').2, norm_div, norm_pow, div_pow, mul_pow (_ ^ 2), pow_right_comm,
      ← mul_div_mul_right _ _ (pow_pos p0 m).ne']
    exact div_le_div_of_nonneg_right b (mul_pos (pow_pos (pow_pos n0 2) m) (pow_pos p0 m)).le
end diophantine_approximation_bounds_7.direct_sum_decomposition
