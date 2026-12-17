module

public import Proofs.independence_sieve_construction
public import Proofs.zmod_lift_independence

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.full_sieve_construction

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
  (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

theorem norm_squared_log_bound {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) (hQq : ((Q : ℝ) ^ R.r') ≤ tendsto_to_zero_transverse_tendsto.q) :
    norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) ^ 2 ≤ ((tendsto_to_zero_transverse_tendsto.I : ℝ) + Fintype.card R.irreducible_complex_representation_data) * Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log tendsto_to_zero_transverse_tendsto.q := by
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hQ : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_q.ne_zero⟩
  have hL := R.local_pair_with_power_expression h
  rw [show R.zmod_two X full_theorem_hypotheses_bundle = kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W _ from rfl, norm_sq_W_eq_H hL]
  refine le_trans (additive_combinatorics_sieve.entropy_upper_bound_log_card hL) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_q_plus_one_bound : (0 : ℝ) < (Q : ℝ) ^ R.r' := pow_pos (by exact_mod_cast R.prime_q.pos) _
  have hlq : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have h_l_bound : Real.log ((Q : ℝ) ^ R.r') ≤ Real.log tendsto_to_zero_transverse_tendsto.q := Real.log_le_log h_q_plus_one_bound hQq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Real.log_pow] at h_l_bound ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card tendsto_to_zero_transverse_tendsto.w.D), Nat.cast_nonneg (α := ℝ) tendsto_to_zero_transverse_tendsto.I,
    Nat.cast_nonneg (α := ℝ) (Fintype.card R.irreducible_complex_representation_data),
    mul_le_mul_of_nonneg_left h_l_bound (mul_nonneg (Nat.cast_nonneg (α := ℝ) tendsto_to_zero_transverse_tendsto.I) (Nat.cast_nonneg (α := ℝ) (Fintype.card tendsto_to_zero_transverse_tendsto.w.D)))]

theorem degree_monotone_circuit_complexity_encoding {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ tendsto_to_zero_transverse_tendsto.x) (hq : (R.q₀ : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ k) :
    (R.chain_module_at_index : ℝ) ≤ 2 * k * tendsto_to_zero_transverse_tendsto.x + 4 := by
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have rational_in_zmultiples_implies_zero : 0 < R.rescaled_eta := div_pos hη (by exact_mod_cast R.h_m0_pos)
  have hf1 : R.rescaled_eta ≤ 1 / 50 := by
    have reduction_coordinate_height_dichotomy : tendsto_to_zero_transverse_tendsto.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have := R.eta_bound_2
    have : tendsto_to_zero_transverse_tendsto.η * tendsto_to_zero_transverse_tendsto.x ^ (-6 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.η := mul_le_of_le_one_right hη.le reduction_coordinate_height_dichotomy
    show tendsto_to_zero_transverse_tendsto.η / R.M₀ ≤ 1 / 50
    linarith [tendsto_to_zero_transverse_tendsto.eta_bound_7]
  have hW : 1 / 2 ≤ R.rescaled_eta * grid_count_param R.rescaled_eta := by
    have h1 : Real.log 2 / R.rescaled_eta - 1 < grid_count_param R.rescaled_eta := Nat.sub_one_lt_floor _
    have h2 : R.rescaled_eta * (Real.log 2 / R.rescaled_eta - 1) = Real.log 2 - R.rescaled_eta := by field_simp
    have h3 := Real.log_two_gt_d9
    nlinarith
  have zero_character_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have h_approx_cond_14 : 0 ≤ R.log_q_zero := Real.log_nonneg zero_character_bounded_denominator
  have h_shift : R.log_q_zero ≤ 1 + k * tendsto_to_zero_transverse_tendsto.x := by
    have hxk : 0 < tendsto_to_zero_transverse_tendsto.x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h1 : R.log_q_zero ≤ Real.log (2 * tendsto_to_zero_transverse_tendsto.x ^ k) := Real.log_le_log (by linarith) hq
    rw [Real.log_mul (by norm_num) hxk.ne', Real.log_rpow (by linarith)] at h1
    have h2 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hy : R.log_q_zero / (R.rescaled_eta * grid_count_param R.rescaled_eta) ≤ 2 * R.log_q_zero := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R.log_q_zero / (R.rescaled_eta * grid_count_param R.rescaled_eta) from div_nonneg h_approx_cond_14 (by linarith))
  show ((⌈R.log_q_zero / (R.rescaled_eta * grid_count_param R.rescaled_eta)⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

theorem N_leq_I_times_x : (tendsto_to_zero_transverse_tendsto.N : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.N)))
    (t := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.I))) (f := tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  calc (∑ b : Fin tendsto_to_zero_transverse_tendsto.I, ((Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℝ)) ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, tendsto_to_zero_transverse_tendsto.x :=
        Finset.sum_le_sum fun b _ => tendsto_to_zero_transverse_tendsto.fiber_card_bound_2 b
    _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by simp

end spectral_character_approximation.full_sieve_construction
