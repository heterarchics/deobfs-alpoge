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
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N h_intro_114 eval_le hle fiber_product_construction h_trace_hyp hN
  obtain ⟨hcc, -, hQ, det_bound_divisibility, -⟩ := (h1 g).1 τ h_intro_114.1
  obtain ⟨P, hP⟩ := posdef_matrix_cholesky _ hQ
  have h_divides_2 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at det_bound_divisibility
    exact IsUnit.of_mul_eq_one_right _ det_bound_divisibility
  obtain ⟨st, b, I, hst⟩ := orthogonal_matrix_property P P⁻¹ (Matrix.mul_nonsing_inv P h_divides_2) (Matrix.nonsing_inv_mul P h_divides_2)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ → ∀ x ∈ real_span_lie 𝔩, st x ∈ real_span_lie 𝔩 := by
    intro 𝔩 slice_witness x hx
    have homogeneous_submodule_as_span : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (integral_form_element_has_property slice_witness.2.1 x hx)
    have e : neg_j_times_tau τ * st x = neg_j_times_tau τ * (cast_to_complex τ * x * cast_to_complex τ) := by
      rw [hst, neg_j_times_tau, Matrix.mul_neg, ← Matrix.mul_assoc, homogeneous_submodule_as_span, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (cast_to_complex τ) x, Matrix.mul_assoc _ (cast_to_complex τ), ← Matrix.mul_assoc (cast_to_complex τ) (cast_to_complex τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ slice_witness).1 x hx
  obtain ⟨-, -, -, ratio_le_sum_cross, -, hpr⟩ := h5 g 𝔥 τ h_intro_114
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_v_bound_2⟩ := h5 g 𝔫 τ eval_le
  obtain ⟨v, ratio_le_sum_cross⟩ := (ratio_le_sum_cross N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, phi_preserves_sum_condition, -⟩ := hpr N v ratio_le_sum_cross
  obtain ⟨p1, p2, main_composite_result_height_bounds, -⟩ := h_v_bound_2 N₀ v₀ hv₀
  have he : homogeneous_prime_annihilator (real_span_lie 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, phi_preserves_sum_condition⟩
  have hp₀ : homogeneous_prime_annihilator (real_span_lie 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, main_composite_result_height_bounds⟩
  have valuation_bound_submodule : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : homogeneous_prime_annihilator (real_span_lie 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [vec_mat_smul_left]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [vec_mat_smul_left, hp₀.id x hx, smul_smul, inv_mul_cancel₀ valuation_bound_submodule]
    · rw [vec_mat_smul_left, vec_mat_smul_left, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_obtain_mid, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_intro_114) (hstab 𝔫 eval_le)
    (lie_span_minimal _ fun A hA => toR_maps_lie_into_integral_form (hle hA)) (normalizer_commutator_in_span fiber_product_construction) (trace_vanishing_on_generated_span h_trace_hyp)
  refine ⟨D, h_obtain_mid.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, etale_lifting_3⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toR_map_int_cast]), fun Y hY => ?_⟩
  have h := etale_lifting_3 _ (toR_maps_lie_into_integral_form hY)
  rw [← toR_map_int_cast, ← toR_map_int_cast, ← Rat.cast_natCast, ← toR_smul, ← toR_preserves_matrix_sub, ← toR_preserves_matrix_mul, toR_preserves_trace] at h
  exact_mod_cast h

end matrix_quadratic_form_bounds
