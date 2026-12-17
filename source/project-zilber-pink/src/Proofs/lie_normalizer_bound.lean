import Proofs.lie_normalizer_bound_2
import Proofs.approximability_algebraic_ops
import Proofs.rational_to_real_matrix

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix rational_to_real_matrix_lie_algebra
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem conclusion_from_three_hypotheses (h1 : inverse_sq_list) (h3 : pade_approximation_main) (h5 : gram_matrix_determinant) : lie_normalizer_bound_property := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 4) * Fintype.card (fin_g_coproduct g × fin_g_coproduct g), approximation_growth_bounds.le_one_of_le_enum hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N h_intro_96 eval_le hle fiber_product_construction h_trace_hyp hN
  obtain ⟨hcc, -, hQ, differentiability_of_matrix_determinant, -⟩ := (h1 g).1 τ h_intro_96.1
  obtain ⟨P, hP⟩ := posdef_matrix_cholesky _ hQ
  have h_divides_2 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at differentiability_of_matrix_determinant
    exact IsUnit.of_mul_eq_one_right _ differentiability_of_matrix_determinant
  obtain ⟨st, b, I, hst⟩ := orthogonal_matrix_property P P⁻¹ (Matrix.mul_nonsing_inv P h_divides_2) (Matrix.nonsing_inv_mul P h_divides_2)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ → ∀ x ∈ real_span_lie 𝔩, st x ∈ real_span_lie 𝔩 := by
    intro 𝔩 slice_witness x hx
    have exists_integer_valued_element_sharing_kernel : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (element_is_positive slice_witness.2.1 x hx)
    have e : neg_j_times_tau τ * st x = neg_j_times_tau τ * (cast_to_complex τ * x * cast_to_complex τ) := by
      rw [hst, neg_j_times_tau, Matrix.mul_neg, ← Matrix.mul_assoc, exists_integer_valued_element_sharing_kernel, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (cast_to_complex τ) x, Matrix.mul_assoc _ (cast_to_complex τ), ← Matrix.mul_assoc (cast_to_complex τ) (cast_to_complex τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ slice_witness).1 x hx
  obtain ⟨-, -, -, boolean_component_weight, -, hpr⟩ := h5 g 𝔥 τ h_intro_96
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_v_bound_2⟩ := h5 g 𝔫 τ eval_le
  obtain ⟨v, boolean_component_weight⟩ := (boolean_component_weight N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, g_inverse_lipschitz, -⟩ := hpr N v boolean_component_weight
  obtain ⟨p1, p2, two_pow_le_ack_three, -⟩ := h_v_bound_2 N₀ v₀ hv₀
  have he : e7_structure (real_span_lie 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, g_inverse_lipschitz⟩
  have hp₀ : e7_structure (real_span_lie 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, two_pow_le_ack_three⟩
  have valuation_bound_submodule_2 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : e7_structure (real_span_lie 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [subst_scaling]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [subst_scaling, hp₀.id x hx, smul_smul, inv_mul_cancel₀ valuation_bound_submodule_2]
    · rw [subst_scaling, subst_scaling, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_obtain_mid, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_intro_96) (hstab 𝔫 eval_le)
    (lie_span_minimal _ fun A hA => toR_maps_lie_into_integral_form (hle hA)) (ad_L_bracket_in_submodule fiber_product_construction) (trace_vanishing_on_generated_span h_trace_hyp)
  refine ⟨D, h_obtain_mid.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, etale_lifting_3⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toR_map_int_cast]), fun Y hY => ?_⟩
  have h := etale_lifting_3 _ (toR_maps_lie_into_integral_form hY)
  rw [← toR_map_int_cast, ← toR_map_int_cast, ← Rat.cast_natCast, ← toR_map_smul, ← toR_preserves_matrix_sub, ← toR_preserves_matrix_mul, toR_preserves_trace] at h
  exact_mod_cast h

end matrix_quadratic_form_bounds
