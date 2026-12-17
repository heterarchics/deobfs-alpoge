import Proofs.partial_deriv_coeff_bound
import Proofs.growth_bound_predicates_2
import Proofs.conjecture_ratios_lattice
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.H
open MvPolynomial Matrix W W.weighted_homogeneous_constructions smoothness_elimination_density.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
theorem dimension16_multivariable_polynomial_existence : almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.hypothesis_dim16_multivar_poly := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (decision_tree_structure (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_degree_d_monomials_le _ d).trans (d2 _ (by simp))
  have D4_vec_mul_injective := d2 1 (by omega)
  have complex_sum_bounded_by := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have derivation_six_is_zero : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have zero_pos_def : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have w_of_EE_identity : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have w_of_WEx_identity : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have triple_product_of_t_minus_one_is_zero : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at D4_vec_mul_injective
  have hW := rational_num_bound N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) w_of_WEx_identity)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) w_of_WEx_identity) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := hs y y.2
    have : IsDomain (PerfectoidData Y 1 z) := weighted_eval_range_is_domain h.divisor_x_is_variable ⟨y, y.2⟩
    rw [← variety_as_common_zeros, ← p2] at ad_H_is_diagonalizable
    obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, v, transfer_integral_closure, galois_analytic_div⟩ := index_type_constructor h.deg p1 pow_four_le_two_pow ad_H_is_diagonalizable (p2 ▸ two_pow_le_ack_three) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, sum_bounded_by_next_growth⟩ := property_R_monotone h hB (by omega) M _ m1 hN v transfer_integral_closure _ galois_analytic_div
    exact ⟨_, by rw [aeval_linear_form_commutes, ← p2, ← finset_product_norm_ratio_alt_form]; exact t2, aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (linear_combination_is_homogeneous w).pderiv, fun μ => conjecture_hypothesis_coercions.P.mono (sum_bounded_by_next_growth μ) (by push_cast; exact hW),
      partial_derivative_divisibility double_poly_map ad_J_is_idempotent_cubed galois_division_valuation (linear_combination_is_homogeneous w) t1⟩
  obtain ⟨m, m1, I, ⟨J, delta_x_expansion_sum⟩, delta_eq_difference⟩ := bounded_independent_columns_decomposition (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J left_kernel_of_one_minus_eps =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) left_kernel_of_one_minus_eps
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) complex_sum_bounded_by))) triple_product_of_t_minus_one_is_zero, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := delta_eq_difference J delta_x_expansion_sum ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.H
