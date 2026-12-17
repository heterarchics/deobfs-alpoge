module
public import Proofs.integral_sequence_limits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R}

theorem imag_part_quadratic_form_lower_bound {n X m drop_prefix_x k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * drop_prefix_x * n ≤ X *
    n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * drop_prefix_x * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have hK : 0 < k + 1 := by linarith
  rw [le_div_iff₀ hK, sub_mul, sub_mul, add_mul, div_mul_cancel₀ m hK.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ k + 2), sq_nonneg ((k + 1) * n -
      X)]

theorem lipschitz_bound_on_map {v : S.embedding_data_witness_weighted_valuation_2} (h : v.entropy_admissibility) (x z z' : S.X) :
    v.eval_right_branch x (v.ν z) - v.eval_right_branch x (v.ν z') ≤ p_adic_norm_formula x * dist z z' := by
  have zero : ∀ p, v.eval_right_branch 0 p = 0 := fun p => by
    simpa [normed_lattice_class.zero_smul'] using h.b_scales_linearly 0 x p
  have minimizer_stability := h.bilinear_lipschitz_bound x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at minimizer_stability
  exact minimizer_stability.trans (mul_le_mul_of_nonneg_left (h.lipschitz_2 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ →
    ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem approximate_function (hn : 0 < R.n) {𝔭 : transcendental_witness} (kernel_nonzero : α ≠ γ) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_intro_var_8 : 𝔭.base_change_data R)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ low_level_map_evaluation_maps_and_complement_decomposition_3,
        R.equidistribution_bound_probabilistic_independence_bounds (𝔭.four_point_cayley_matrix (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_3)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let drop_prefix_x := dist z₀ (S.is_rat_trunc a z₀)
    let m := lift_sum_formula R.n S.κ (fun j => w (α, j)) - lift_sum_formula R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) w) ≤ drop_prefix_x + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (p_adic_norm_formula z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * drop_prefix_x *
          p_adic_norm_formula z₀) ≤
        𝔭.depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).ν z₀) := by
  dsimp only
  obtain ⟨F⟩ := S.nonempty_schmidt_data one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero hz w (function_injective k) a
  have hL' : ∃ low_level_map_evaluation_maps_and_complement_decomposition_3, R.equidistribution_bound_probabilistic_independence_bounds (den 𝔭 • Z α + 𝔭.summand_weight • Z γ) low_level_map_evaluation_maps_and_complement_decomposition_3 := by simpa only [fourier_expansion_as_linear_combination] using hL
  obtain ⟨x, y, rep, fibre, lower, upper, Z_satisfies_relation⟩ :=
      S.main_diophantine_approximation_result_witness_weighted_valuation hn F one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero k.succ_pos (function_injective k) hw
    𝔭.summand_weight (den 𝔭) (num_den_in_ring_of_int_seq h_intro_var_8).1 (num_den_in_ring_of_int_seq h_intro_var_8).2 (num_den_coprime_nondivisible_eventually h_intro_var_8 k) hL'
  have node := general_depth_height_inequality_arithmetic_config_height_3 F h_intro_var_8 rep fibre
  have minimizer_stability := lipschitz_bound_on_map (S.f_prime_additive h_intro_var_8) x (S.is_rat_trunc a (S.K Z w)) (S.K Z w)
  rw [dist_comm] at minimizer_stability
  have hd : 0 ≤ 𝔭.depth R := (tendsto_log_u_div_J h_intro_var_8).2
  push_cast at lower upper
  have product_upper_set := mul_le_mul_of_nonneg_left (imag_part_quadratic_form_lower_bound (Nat.cast_nonneg k) lower) hd
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by rw [fourier_expansion_as_linear_combination]; simpa only [Nat.cast_add,
      Nat.cast_one] using Z_satisfies_relation, ?_⟩
  rw [S.D_smul_eq, (S.f_prime_additive h_intro_var_8).b_scales_linearly]
  push_cast
  simp only [div_eq_mul_inv] at product_upper_set ⊢
  have k_positive : (0 : ℝ) < k + 1 := by positivity
  set c : ℝ := ((k : ℝ) + 1)⁻¹
  have c0 : 0 ≤ c := inv_nonneg.2 k_positive.le
  have one : ∀ t : ℝ, c * ((k + 1) * t) = t := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ k_positive.ne', one_mul]
  have short : c * (p_adic_norm_formula x * dist (S.K Z w) (S.is_rat_trunc a (S.K Z w))) ≤ p_adic_norm_formula (S.K Z w) *
      dist (S.K Z w) (S.is_rat_trunc a (S.K Z w)) := by
    calc _ ≤ c * ((k + 1) * (p_adic_norm_formula (S.K Z w) * dist (S.K Z w) (S.is_rat_trunc a (S.K Z w)))) := by
          exact mul_le_mul_of_nonneg_left
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right upper dist_nonneg) c0
      _ = _ := one _
  have e := one (S.D (S.K Z w))
  linarith [mul_le_mul_of_nonneg_left node c0, mul_le_mul_of_nonneg_left minimizer_stability (mul_nonneg hd c0),
    mul_le_mul_of_nonneg_left short hd]

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
