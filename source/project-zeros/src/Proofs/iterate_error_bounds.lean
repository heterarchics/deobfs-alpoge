module
public import Proofs.galois_field_counting_step
public import Proofs.sieve_modulus_iteration
public import Proofs.projection_contraction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace filtration_data_field_galois_approximation
open additive_combinatorics_sieve.filtration_data_field_galois_approximation (integral_weighted_by_length integral_weighted_nonneg integral_weighted_bound_sieve_error_approximation error_function_conditions iterated_sqrt_mul iterated_sqrt_mul_positive iterated_sqrt_mul_succ
  iterated_sqrt_mul_zero first_crossing_below_bound step_up_from_b4_to_b3 sqrt_b_pow_six sieve_modulus_bounded_by_q)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_error_existence.mono {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S l : ℝ} {e : ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {X X' E E' : ℝ} (h : bounded_error_existence w ω S l e β q X E) (hX : X ≤ X') (hE : E ≤ E') : bounded_error_existence w ω S l e β q X' E' := by
  obtain ⟨B, err, hH, hB, h_sum_bound_3⟩ := h
  exact ⟨B, err, hH, by linarith, by linarith⟩

namespace diophantine_approximation_triple
variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G AuxiliaryDataStructure l : ℝ} {b sigma_embedding_s_component K : ℕ} (hs : diophantine_approximation_triple w ω S G AuxiliaryDataStructure l b sigma_embedding_s_component K)
include hs

theorem log_b_nonneg_step_instance_bounds : 0 ≤ Real.log b := by
  exact le_trans zero_le_one hs.log_b_at_least_one

private theorem card_x_le_S {x : ℝ} (hx : x ≤ S ^ (1 / 4 : ℝ)) :
    (Fintype.card w.D : ℝ) * x ≤ S := by
  have hS1 := hs.S_at_least_1
  have hq : S ^ (1 / 4 : ℝ) ≤ Real.sqrt S := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have h2 := main_construction_data_additive_combinatorics_sieve.ultrafilter_growth_data.card_D_sqrt_S_le_half_S w hs.reg
  have h3 : (Fintype.card w.D : ℝ) * x ≤ (Fintype.card w.D : ℝ) * Real.sqrt S :=
    mul_le_mul_of_nonneg_left (hx.trans hq) hd
  linarith

theorem b4_S20_le_b6 : ((b ^ 4 : ℕ) : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
  have h := hs.S_pow_21_leq_b
  have h1 := hs.S_at_least_1
  have hS : S ^ 20 ≤ S ^ 42 := pow_le_pow_right₀ h1 (by norm_num)
  have hS0 : 0 ≤ S ^ 21 := by positivity
  have h2 : S ^ 42 ≤ (b : ℝ) ^ 2 := by
    have : S ^ 42 = (S ^ 21) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hS0 h 2
  have h_vanishing_lift : (0 : ℝ) ≤ (b : ℝ) ^ 4 := by positivity
  push_cast
  have : (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * (b : ℝ) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hS.trans h2) h_vanishing_lift

theorem entropy_weight [NeZero b] {β : L ≃ₐ[ℚ] L} {e₀ : ℝ → ℝ≥0} (he₀ : error_function_conditions l e₀) {X₀ E₀ x_zero w_val_4 : ℝ} {R : ℕ}
    (h_minkowski_approx : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (alg_dep_matroid_closure : S ^ (1 / 4 : ℝ) ≤ S)
    (h_witness_59 : 2 * l * S ^ (1 / 4 : ℝ) + x_zero ≤ l * S) (h_sum_elim_comp : w_val_4 ≤ S ^ (-(1 / 2) : ℝ))
    (fourier_parity : S ^ (-(1 / 2) : ℝ) ≤ 1) (hX : X₀ + 2 * R * hs.U ≤ x_zero) (hE : E₀ + R * (12 / S) ≤ w_val_4)
    (h0 : bounded_error_existence w ω S l e₀ β (b ^ 6) X₀ E₀) :
    ∀ r ≤ R, bounded_error_existence w ω S l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) β (b ^ 6) (X₀ + 2 * r * hs.U) (E₀ + r * (12 / S)) := by
  have h_bound_56 : 0 ≤ hs.U := by
    unfold U; have := hs.l_positive; have := hs.min_level; positivity
  have hb1 := hs.b_at_least_one
  have h_log_pow_six : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have log_pow_four : Real.log ((b ^ 4 : ℕ) : ℝ) = 4 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hlb := hs.log_b_nonneg_step_instance_bounds
  have h_param_constraints_3 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.bound_from_card_log (Nat.le_self_pow (by norm_num) b) (by rw [h_log_pow_six]; exact card_x_le_S hs h_minkowski_approx)
  have size_constraints : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 4) :=
    hs.bound_from_card_log (Nat.le_self_pow (by norm_num) b)
      (by rw [log_pow_four]; exact card_x_le_S hs (by linarith))
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    have h_bounded_growth_2 := ih (by omega)
    have h_approx_cond_14 := he₀.iterate K r
    have hm := integral_weighted_bound_sieve_error_approximation hs.l_positive h_approx_cond_14
    have hm0 := integral_weighted_nonneg hs.l_positive.le ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀)
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have x_le_shift : X₀ + 2 * r * hs.U + 2 * hs.U ≤ x_zero := by nlinarith
    have h12 : (0 : ℝ) ≤ 12 / S := by have := hs.S_at_least_1; positivity
    have h_alg_map_nonzero : E₀ + r * (12 / S) + 12 / S ≤ w_val_4 := by nlinarith
    have hEpos : (0 : ℝ) ≤ 2 / S := by have := hs.S_at_least_1; positivity
    have h_block_off_diag : 2 / S + 10 / S = 12 / S := by ring
    have eval_sum_result : (0 : ℝ) ≤ 10 / S := by have := hs.S_at_least_1; positivity
    have h_log_norm_bound : integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_minkowski_approx (by positivity) (by linarith [hs.l_positive])]
    have h1 := hs.bounded_shrink_instance h_approx_cond_14 h_param_constraints_3 size_constraints hs.b4_S20_le_b6
      (by rw [h_log_pow_six]; nlinarith [hs.lS_leq_G]) (by linarith) h_bounded_growth_2
    have etale_lifting_3 : integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
        integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) ≤ l * S := by
      have c := hs.linear_x_plus_const_le_U h_approx_cond_14 (x := 2 * Real.log b) (by linarith) (by linarith)
      have hmb : 0 ≤ integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) * (2 * Real.log b) := mul_nonneg hm0 (by linarith)
      have : integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
          integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) =
          integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[r] e₀) * (6 * Real.log b) + (X₀ + 2 * r * hs.U) + 2 * S ^ 45 := by ring
      rw [this]; linarith
    have h2 := hs.bounded_step_instance (q := b ^ 6) (q₀ := b ^ 4) h_approx_cond_14 (Nat.pow_le_pow_right (by omega) (by norm_num))
      (by rw [h_log_pow_six]; exact h_minkowski_approx)
      (by rw [h_log_pow_six, log_pow_four]; exact etale_lifting_3)
      (by linarith) (sqrt_b_pow_six b).symm h1
    rw [← Function.iterate_succ_apply' (upper_bound_function_additive_combinatorics_sieve K) r e₀] at h2
    refine h2.mono ?_ ?_
    · rw [h_log_pow_six, log_pow_four]
      have c1 := hs.linear_x_plus_const_le_U h_approx_cond_14 (x := 6 * Real.log b - 4 * Real.log b) (by linarith) (by linarith)
      have c2 := hs.log_b_upper_bound h_approx_cond_14
      push_cast
      linarith
    · push_cast; nlinarith

end diophantine_approximation_triple

namespace diophantine_approximation_triple
variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G AuxiliaryDataStructure l : ℝ} {b sigma_embedding_s_component K : ℕ} (hs : diophantine_approximation_triple w ω S G AuxiliaryDataStructure l b sigma_embedding_s_component K)
include hs

theorem iterate_i_steps [NeZero b] {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {i : ℕ} (h_j_bound_2 : ∀ j < i, b ^ 4 ≤ iterated_sqrt_mul b q j)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) {e' : ℝ → ℝ≥0} (coroot_commutes_with_other_e : error_function_conditions l e') {X₁ E₁ x_zero w_val_4 : ℝ}
    (h_witness_59 : 2 * l * S ^ (1 / 4 : ℝ) + x_zero ≤ l * S) (h_sum_elim_comp : w_val_4 ≤ S ^ (-(1 / 2) : ℝ))
    (hX : X₁ + i * hs.U ≤ x_zero) (hE : E₁ + i * (10 / S) ≤ w_val_4)
    (h0 : bounded_error_existence w ω S l e' β (iterated_sqrt_mul b q i) X₁ E₁) :
    ∀ t ≤ i, bounded_error_existence w ω S l ((upper_bound_function_additive_combinatorics_sieve K)^[t] e') β (iterated_sqrt_mul b q (i - t)) (X₁ + t * hs.U) (E₁ + t * (10 / S)) := by
  have h_bound_56 : 0 ≤ hs.U := by
    unfold U; have := hs.l_positive; have := hs.min_level; positivity
  have eval_sum_result : (0 : ℝ) ≤ 10 / S := by have := hs.S_at_least_1; positivity
  have hb1 := hs.b_at_least_one
  have integral_valued_implies_bounded_denominator : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle := sieve_modulus_bounded_by_q hb1 h_j_bound_2
  have h_log_finrank_le : ∀ j ≤ i, Real.log (iterated_sqrt_mul b q j) ≤ S ^ (1 / 4 : ℝ) := fun j hj => by
    have h1 : (1 : ℝ) ≤ iterated_sqrt_mul b q j := by exact_mod_cast iterated_sqrt_mul_positive hb1 integral_valued_implies_bounded_denominator j
    exact le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle j hj)) hq
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have h_bounded_growth_2 := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - t = j + 1 := ⟨i - (t + 1), by omega⟩
    have hji : i - (t + 1) = j := by omega
    rw [hj] at h_bounded_growth_2
    rw [hji]
    have h_approx_cond_14 := coroot_commutes_with_other_e.iterate K t
    have hm := integral_weighted_bound_sieve_error_approximation hs.l_positive h_approx_cond_14
    have hm0 := integral_weighted_nonneg hs.l_positive.le ((upper_bound_function_additive_combinatorics_sieve K)^[t] e')
    have log_bound_32 : (t : ℝ) + 1 ≤ i := by exact_mod_cast ht
    have fderiv_input : X₁ + t * hs.U + hs.U ≤ x_zero := by nlinarith
    have jacobian_nondegenerate : E₁ + t * (10 / S) + 10 / S ≤ w_val_4 := by nlinarith
    have h_next_step := h_log_finrank_le (j + 1) (by omega)
    have h_log_nonneg_69 : 0 ≤ Real.log (iterated_sqrt_mul b q (j + 1)) := Real.log_nonneg (by
      exact_mod_cast iterated_sqrt_mul_positive hb1 integral_valued_implies_bounded_denominator (j + 1))
    have h_log_norm_bound : integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[t] e') * Real.log (iterated_sqrt_mul b q (j + 1)) ≤
        2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_next_step h_log_nonneg_69 (by linarith [hs.l_positive])]
    have h2 := hs.bounded_step_instance (q := iterated_sqrt_mul b q j) (q₀ := iterated_sqrt_mul b q (j + 1)) h_approx_cond_14 (h_j_bound_2 j (by omega))
      (h_log_finrank_le j (by omega)) (by linarith) (by linarith) (iterated_sqrt_mul_succ b q j) h_bounded_growth_2
    rw [← Function.iterate_succ_apply' (upper_bound_function_additive_combinatorics_sieve K) t e'] at h2
    refine h2.mono ?_ ?_
    · have c2 := hs.log_b_upper_bound h_approx_cond_14
      push_cast
      linarith
    · push_cast; linarith

theorem fold_list [NeZero b] {β : L ≃ₐ[ℚ] L} {e₀ : ℝ → ℝ≥0} (he₀ : error_function_conditions l e₀) {X₀ E₀ : ℝ} {N : ℕ}
    (h0 : bounded_error_existence w ω S l e₀ β (b ^ 6) X₀ E₀) (q : ℕ) [NeZero q] (hbq : b ≤ q)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hN : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b)
    (h_minkowski_approx : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (alg_dep_matroid_closure : S ^ (1 / 4 : ℝ) ≤ S)
    (h_witness_59 : 2 * l * S ^ (1 / 4 : ℝ) + (X₀ + (2 * N + 1) * hs.U) ≤ l * S)
    (h_sum_elim_comp : E₀ + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ)) (fourier_parity : S ^ (-(1 / 2) : ℝ) ≤ 1) :
    bounded_error_existence w ω S l ((upper_bound_function_additive_combinatorics_sieve K)^[N] e₀) β q (X₀ + (2 * N + 1) * hs.U) (E₀ + (12 * N + 2) / S) := by
  have h_bound_56 : 0 ≤ hs.U := by
    unfold U; have := hs.l_positive; have := hs.min_level; positivity
  have hS1 := hs.S_at_least_1
  have hS0 : 0 < S := by linarith
  have hb1 := hs.b_at_least_one
  have integral_valued_implies_bounded_denominator : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlb := hs.log_b_nonneg_step_instance_bounds
  obtain ⟨i, epsilon_bound_v2, aeval_homogeneous_scaling_span_integrality_transcendence, h_det_norm_lower_bound⟩ := first_crossing_below_bound hb1 integral_valued_implies_bounded_denominator hN
  set R := N - i with hR
  have h_s_eq : (R : ℝ) + i = N := by
    have : R + i = N := by omega
    exact_mod_cast this
  have r_nonneg : (0 : ℝ) ≤ R := by positivity
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := by positivity
  have h_prop_6 := hs.entropy_weight he₀ (R := R) h_minkowski_approx alg_dep_matroid_closure h_witness_59 h_sum_elim_comp fourier_parity (by nlinarith) (by
      have : (R : ℝ) * (12 / S) ≤ (12 * N + 2) / S := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]; nlinarith
      linarith) h0 R le_rfl
  have hle := sieve_modulus_bounded_by_q hb1 h_det_norm_lower_bound
  have h_house_power : (1 : ℝ) ≤ iterated_sqrt_mul b q i := by exact_mod_cast iterated_sqrt_mul_positive hb1 integral_valued_implies_bounded_denominator i
  have log_iterated_sqrt_bound : Real.log (iterated_sqrt_mul b q i) ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle i le_rfl)) hq
  have bil_inv_bound : b ≤ iterated_sqrt_mul b q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa [iterated_sqrt_mul_zero] using hbq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := step_up_from_b4_to_b3 (h_det_norm_lower_bound j (by omega))
      exact le_trans (Nat.le_self_pow (by norm_num) b) this
  have h_log_pow_six : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have h_param_constraints_3 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.bound_from_card_log (Nat.le_self_pow (by norm_num) b) (by rw [h_log_pow_six]; exact card_x_le_S hs h_minkowski_approx)
  have size_bound_4 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => iterated_sqrt_mul b q i) :=
    hs.bound_from_card_log bil_inv_bound (card_x_le_S hs log_iterated_sqrt_bound)
  have h_eq_q : (iterated_sqrt_mul b q i : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have h4 : (iterated_sqrt_mul b q i : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast aeval_homogeneous_scaling_span_integrality_transcendence.le
    have := hs.b4_S20_le_b6
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  have iterate_result := he₀.iterate K R
  have hm := integral_weighted_bound_sieve_error_approximation hs.l_positive iterate_result
  have hm0 := integral_weighted_nonneg hs.l_positive.le ((upper_bound_function_additive_combinatorics_sieve K)^[R] e₀)
  have h_log_norm_bound : integral_weighted_by_length l ((upper_bound_function_additive_combinatorics_sieve K)^[R] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul hm h_minkowski_approx (by positivity) (by linarith [hs.l_positive])]
  have hXR : X₀ + 2 * R * hs.U + hs.U + i * hs.U ≤ X₀ + (2 * N + 1) * hs.U := by nlinarith
  have h12 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) ≤ (12 * N + 2) / S := by
    have e1 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) = (12 * R + 2 + 10 * i) / S := by ring
    rw [e1, div_le_div_iff_of_pos_right hS0]; nlinarith
  have h_nonneg_product_46 : (0 : ℝ) ≤ (R : ℝ) * (12 / S) := by positivity
  have h_nonneg_product_48 : (0 : ℝ) ≤ (i : ℝ) * (10 / S) := by positivity
  have h_pow_pos_3 : (0 : ℝ) ≤ 2 / S := by positivity
  have h_approx_cond_14 := hs.bounded_shrink_instance iterate_result h_param_constraints_3 size_bound_4 h_eq_q (by rw [h_log_pow_six]; nlinarith [hs.lS_leq_G])
    (by linarith) h_prop_6
  have log_nonneg_20 : 0 ≤ Real.log (iterated_sqrt_mul b q i) := Real.log_nonneg h_house_power
  have h_log_iterated_sqrt : Real.log (iterated_sqrt_mul b q i) ≤ Real.log ((b ^ 6 : ℕ) : ℝ) := by
    have h_lower_bound_l : ((b ^ 4 : ℕ) : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Real.log_le_log (by linarith) (le_trans (by exact_mod_cast aeval_homogeneous_scaling_span_integrality_transcendence.le) h_lower_bound_l)
  have height_bound_4 := hs.linear_x_plus_const_le_U iterate_result (x := Real.log ((b ^ 6 : ℕ) : ℝ) - Real.log (iterated_sqrt_mul b q i))
    (by linarith) (by rw [h_log_pow_six] at h_log_iterated_sqrt ⊢; linarith)
  have h_component_weight_2 := h_approx_cond_14.mono (X' := X₀ + 2 * R * hs.U + hs.U) (E' := E₀ + R * (12 / S) + 2 / S) (by linarith) le_rfl
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := hs.iterate_i_steps h_det_norm_lower_bound hq iterate_result (x_zero := X₀ + (2 * N + 1) * hs.U) (w_val_4 := E₀ + (12 * N + 2) / S) h_witness_59 h_sum_elim_comp
    (by linarith) (by linarith) h_component_weight_2 i le_rfl
  rw [Nat.sub_self] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_final_bound_2 : bounded_error_existence w ω S l ((upper_bound_function_additive_combinatorics_sieve K)^[i] ((upper_bound_function_additive_combinatorics_sieve K)^[R] e₀)) β q (X₀ + 2 * R * hs.U + hs.U + i * hs.U)
      (E₀ + R * (12 / S) + 2 / S + i * (10 / S)) := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  rw [← Function.iterate_add_apply] at h_final_bound_2
  have i_le_k_pow13 : i + R = N := by omega
  rw [i_le_k_pow13] at h_final_bound_2
  exact h_final_bound_2.mono (by linarith) (by linarith)

end diophantine_approximation_triple

end filtration_data_field_galois_approximation

end additive_combinatorics_sieve.Field.field_galois_approximation
