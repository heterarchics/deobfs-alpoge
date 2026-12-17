import Proofs.witt_vector_evaluation_5
import Proofs.witt_reindex_weight

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

private theorem pull_degree_preserves_mv_polynomial_degree (F : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) : D.pullback_hom_alpha_beta (pull p (alg_closure p) D.n .inl F) = D.pullback_hom_alpha F := by
  have h1 : pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (alg_closure p) _ (fun s => teichm_ller_lift p (fun _ : α ⊕ β => D.n) (alg_closure p) (Sum.inl s)) F := rfl
  rw [pullback_hom_alpha_beta, pullback_hom_alpha, h1, bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.pull_commutes_with_witt_eval]
  simp only [bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.map_commutes_with_ghost_component]
  rfl

private theorem rel_map_equals_eval2 (l : β) :
    WittVector.map (pull p (alg_closure p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (alg_closure p) D.n D.den D.num l) = D.eval_map_composite (some (.inl l)) := by
  simp only [rel, eval_map_composite, extended_polynomial_system, witt_eval_hom_witt_vector_polynomial_idioms, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_commutes_with_eval2, bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.map_commutes_with_ghost_component, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_dim_bound : 2 * b ≤ D.k') (he : e * D.N ≤ b) {A : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)}
    {Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 b) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 b)
    (h : algebraMap _ D.Field D.coeff_zero_power ^ e * D.evaluation_hom_ext A = algebraMap _ D.Field Q) :
    D.pullback_hom_alpha D.coeff_zero_power ^ (e + D.n * (2 * b - 1)) * D.pullback_hom_alpha_beta (D.T A) -
      D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * (2 * b)) * D.pullback_hom_alpha Q ∈
        D.target_submodule_def * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨d_a_param, hpd⟩ : ∃ d_a_param, pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) D.coeff_zero_power = d_a_param := ⟨_, rfl⟩
  have d_le_b : witt_denominator_power p (alg_closure p) D.n (β := β) D.den = d_a_param := D.pull_operation_denominator_identity.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = d_a_param ^ e * A - pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have coeff_eval_eq : ev (alg_closure p) _ D.evaluation_2 A' = 0 := by
    change D.evaluation_hom_ext A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.pull_preserves_algebra_map_witt_vector_filtration_main, D.pull_preserves_algebra_map_witt_vector_filtration_main, h, sub_self]
  have h_homogeneous_in_set : witt_vanishing_criterion p (alg_closure p) D.n D.den D.num A' :=
    D.build_monic_poly p (alg_closure p) α β D.Field D.n D.den D.num D.evaluation_2 A' D.n_positive D.evaluation_injective_on_inl D.denominator_constant_term_nonzero
      D.denominator_times_right_injection coeff_eval_eq
  have second_deriv_bound := D.main_existence_result (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_pull_weight_2 : pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 b :=
    second_deriv_bound.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have house_pow_le_pow_house : d_a_param ^ e ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (e * D.N : ℕ) := by
    have := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.norm_bounded_degree_in_ideal (β := β) D.n_positive D.den_total_degree_le_n) e
    rw [d_le_b] at this
    simpa [Nat.cast_mul] using this
  have mem_weight_le_submodule : A' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold (norm_set_mul house_pow_le_pow_house hA) ?_)
      (bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold h_pull_weight_2 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.witt_vanishing_implies (2 * b) A' (by omega) mem_weight_le_submodule h_homogeneous_in_set
  rw [d_le_b] at hT
  have h_d_t_eq : D.T A' = d_a_param ^ e * D.T A - pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) Q * d_a_param ^ D.n := by
    have h_q_plus_one_bound : D.T (pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) Q) = pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) Q * d_a_param ^ D.n := by
      rw [← mul_one (pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) Q), D.torus_le_image_under_local_hom, D.T_one, mul_one, d_le_b]
    rw [hA', map_sub, h_q_plus_one_bound, ← hpd, ← map_pow, D.torus_le_image_under_local_hom]
  have v_le_bound_expr : d_a_param ^ (e + D.n * (2 * b - 1)) * D.T A - d_a_param ^ (D.n * (2 * b)) * pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) Q =
      d_a_param ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_d_t_eq, h2]
    ring
  have h_ideal_membership_6 : (evaluation_submodule_bounded_height_framework p (alg_closure p) D.n (2 * b) (rel p (alg_closure p) D.n D.den D.num)).map D.pullback_hom_alpha_beta.toLinearMap ≤ D.target_submodule_def :=
    ((D.main_existence_result (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2 (some ∘ Sum.inl) _ D.eval_map_composite (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.rel_map_equals_eval2 l]).trans (bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.witt_vector_index_monotone h_dim_bound _)
  have total_coeff_degree : ∀ c : ℝ, (weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 c).map D.pullback_hom_alpha_beta.toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.main_existence_result (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.pullback_hom_alpha_beta.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← v_le_bound_expr] at h1
  have h2 := mul_le_mul' h_ideal_membership_6 (total_coeff_degree _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.pull_degree_preserves_mv_polynomial_degree,
    D.pull_degree_preserves_mv_polynomial_degree] at h2
  exact h2

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
