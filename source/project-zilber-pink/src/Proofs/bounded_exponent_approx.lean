import Proofs.analytic_chart_existence
import Proofs.analytic_polynomial_approximation_2
import Proofs.bounded_lattice_basis
import Proofs.analytic_jacobian_determinant

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Filter Metric almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}

open Polynomial in
theorem existence_of_bounded_exponent_analytic_polynomial_approximation (sq_implies : def_finite_stratification) (monomial_inverse_map : def_integral_approximation_bound) (product_height : group_action_analytic_solution.m_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lo : Z.lub_bound_property) (auxiliary_approximation_existence_transcendence_valuation_bounds : exponential_decay_bound_transcendence_main_hypotheses) (adjoin_computation_bound_from_galois : main_claim_30) (c : chart_data_structure D)
    (b : D.Base 3 θ 𝒯) : ∃ k : ℕ, ∀ P (c₀ : ℝ), 0 < c₀ → ∀ᶠ k₁ : ℕ in atTop, ∀ y V (B : ℕ) (X : ℝ), D.approximable_by_witness P c₀ y → D.compatible_tau_lie V y → D.valuation_divisibility_property_bounded_integer_matrix_constructions V B →
      2 ≤ X → B ≤ X → Real.exp (-X) ≤ product_norm_ratio_sum D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ analytic_with_poly_derivatives θ V y (D.product_height V y) (Real.exp (X ^ k₁) ^ k) Y := by
  obtain ⟨k, st⟩ := extend_negative_coefficient c
  obtain ⟨c₁, c₂, wronskian_growth_bound⟩ := basis_decomposition_with_bounds (D := D) adjoin_computation_bound_from_galois
  obtain ⟨w, -, hw⟩ := b.full
  have theta_specialization : ∀ i, D.symplectic_change_of_basis 3 (w * 1) fun y => θ y i := fun i =>
    (hw 1 _).2 ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X i).symm⟩
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D))
  refine ⟨k, fun P c₀ c0 => ?_⟩
  obtain ⟨𝒞, fin, block_to_move_alt⟩ := sq_implies D P c₀ c0
  obtain ⟨A, hA⟩ := monomial_inverse_map D P c₀ c0
  obtain ⟨K, hK⟩ := exists_nat_ge A
  refine ((eventually_all_finite fin (p := fun a (k₁ : ℕ) => ∀ y V (B : ℕ) (X : ℝ), y ∈ a.set → D.approximable_by_witness P c₀ y → D.compatible_tau_lie V y → D.valuation_divisibility_property_bounded_integer_matrix_constructions V B →
    2 ≤ X → B ≤ X → Real.exp (-X) ≤ product_norm_ratio_sum D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ analytic_with_poly_derivatives θ V y (D.product_height V y) (Real.exp (X ^ k₁) ^ k) Y)).2
      fun a _ => ?_).mono fun k₁ h y V B X r => let ⟨a, ha, m⟩ := block_to_move_alt y r; h a ha y V B X m r
  obtain ⟨E₀, co⟩ := index_type_constructor (fun i => (jet_implies _).1 (b.jet_implies i).1) lo Z.ultraproduct_germs_and_hyperfilter.analytic_det_one_holds (group_action_analytic_solution.bordered_matrix_and_killing_form.growth_rate_existence lie_algebra_property_instance lie_instance product_height) cn b theta_specialization m1 a
  obtain ⟨C₂, C0, choice_q_H_pi_bound⟩ := auxiliary_approximation_existence_transcendence_valuation_bounds D κ θ 𝒯 b a
  obtain ⟨e, he⟩ := real_polynomial_big_O_power (((C (K : ℝ) * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ + (C (K : ℝ) * X ^ 2 + 3) ^ c₁ + (1 + C |E₀|) * (1 + (X + C C₂) * C C₂))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at he
  filter_upwards [eventually_ge_atTop e] with k₁ hk y V B X m r o d span_of_pair fast_growth_property dp
  replace he := (he X span_of_pair).trans (pow_le_pow_right₀ (by linarith) hk)
  generalize X ^ k₁ = Z at he ⊢
  obtain ⟨v, v1, v2⟩ := hA V y B r o d
  obtain ⟨n, t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := wronskian_growth_bound V y (K * B ^ 2) o (bounded_lattice_predicate o d.1 (fun i j => by
    exact_mod_cast (v1 i j).trans (mul_le_mul_of_nonneg_right hK (by positivity))) v2)
  have s1 : (((K * B ^ 2 + 3) ^ c₁ : ℕ) : ℝ) ≤ (K * X ^ 2 + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K * B ^ 2 + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((K * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K * B ^ 2 + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have cancellation_mod_three : ‖y‖ ≤ (X + C₂) * C₂ := by
    have a1 := (dp.trans (choice_q_H_pi_bound y m).2).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₂] : C₂ ≤ Real.exp C₂)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at a1
    rw [← div_le_iff₀ C0]
    linarith
  have existence_bound_nat_param := mul_le_mul (le_abs_self E₀) (add_le_add le_rfl cancellation_mod_three : 1 + ‖y‖ ≤ _) (by positivity) (abs_nonneg E₀)
  have iterated_ack_right_bound : 0 ≤ |E₀| * (1 + (X + C₂) * C₂) := by positivity
  have e6_weight_finset := norm_nonneg y
  have e7_weight_finset : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_combined_bound : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_shift_result := Real.add_one_le_exp Z
  rw [add_mul 1, one_mul] at he
  refine ⟨Y, by linarith, st κ θ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) sum_bounded_by_next_growth opaque_implication_3 fun g submonoid_element_is_nonsingular hg => ?_⟩
  rw [← double_poly_map] at hg
  obtain ⟨i₀, I, -, q⟩ := co g (Real.exp Z)⁻¹ (fun i v => matrix_quadratic_form_bounds.F.proportional_entries_from θ i (g *ᵥ c.pt v)) submonoid_element_is_nonsingular (by rwa [hg]) (by
    rw [hg, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)) fun _ _ _ => rfl
  exact ⟨i₀, I, q⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
