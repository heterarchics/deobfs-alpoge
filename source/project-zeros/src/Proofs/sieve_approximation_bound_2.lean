module

public import Proofs.p_adic_sieve_approximation
import Proofs.eval_transvection_distance
public import Proofs.upper_triangular_shear
public import Proofs.rational_approximation_bound
import Proofs.sl2_approximation
public import Proofs.perm_group_action_commutes
public import Proofs.rational_approximation_projection
import Proofs.weighted_prime_exception_bound
import Proofs.lift_construction_height_bound
import Proofs.shifted_step_subobject
import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

private theorem ratio_bound_for_large_X {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 4) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_log_height_nonneg_4 : 0 < X := by linarith
  have h5 : (300 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have h_iterated_bound_3 : 0 ≤ X ^ 5 := by positivity
  have key : 1280000 * X ^ 5 ≤ Λ := by
    have e : X ^ 10 = X ^ 5 * X ^ 5 := by ring
    nlinarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 4 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 4 * (64 * X) = 1280000 * X ^ 5 := by ring
  linarith

private theorem polynomial_inequality_bound_additive_combinatorics_sieve_3 {X k r b L : ℝ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hr : 0 ≤ r) (h_ker_finrank_eq : k * r ≤ X) (hb : b ≤ X)
    (hL : L ≤ X) : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) ≤ 20000 * X ^ 4 := by
  have ha0 : 0 ≤ k * r := mul_nonneg hk hr
  have hsq : (k * r) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 h_ker_finrank_eq 2
  have h1 : (k * r) ^ 2 * L ≤ X ^ 2 * X := by
    calc (k * r) ^ 2 * L ≤ (k * r) ^ 2 * X := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hsq (by linarith)
  have h2 : b + 2000 * (k * r) ^ 2 * L ≤ X + 2000 * X ^ 3 := by nlinarith
  have hY : 0 ≤ X + 2000 * X ^ 3 := by positivity
  have h3 : 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * X * (X + 2000 * X ^ 3) := by
    calc 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * (k * r) * (X + 2000 * X ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * X * (X + 2000 * X ^ 3) := mul_le_mul_of_nonneg_right (by linarith) hY
  have h4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have e : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) = 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) := by ring
  rw [e]
  nlinarith

private theorem cardinality_and_parameter_bounds {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

private theorem sqrt_bound_one {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

set_option maxHeartbeats 800000 in
theorem main_approximation_bound_additive_combinatorics_sieve_3 (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (const_coeff_one : 1 ≤ homogeneous_approximation) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg) (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    {k : ℕ} (hk : 3 ≤ k) (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      μ ≤ homogeneous_approximation ∧ 2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (V : Option (σ₀ ⊕ σ₁) → product_finite_type → ℤ) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (c : Fin k → ℤ) (hc : Function.Injective c) (u : ℤ) (hu : ∀ v, c v ≠ u)
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) (log_u_bound : Real.log (1 + |(u : ℝ)|) ≤ T)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective (fun v => (c v : ZMod P)) ∧ ∀ v, (c v : ZMod P) ≠ u)
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : product_finite_type → ℤ} {τ₀ τ' radius_x : ℝ} (v_bound_2 : Loc V₀)
    (term_errhno : probability_x (fun ω => V₀ ω ≠ V none ω + u * V (some (.inr j)) ω) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.A.M.F} (hx₀ : x.step_mean = 0) (hxA : w.approximation_sequence x R B e)
    (hx : ω.weight_exception_sum_bound radius_x fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n),
      valid_modular_assignment τ' E' (fun α => Option.elim α V₀ fun β => V (some β)) → dist (w.A.field_map P x) (w.cone_module_from_family P n b E') ≤ e)
    (hε : radius_x + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair ((u : ℚ), 1)).is_rat_of) x ≤ 3 * (e₁ + e) + 2 * homogeneous_approximation * T / k + 10 := by
  classical
  have transition_matrix_existence : 0 < k := by omega
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast transition_matrix_existence
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.d.nonneg_D_when_N_zero (hfin ⟨0, transition_matrix_existence⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have r_nonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, transition_matrix_existence⟩)
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  set parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -(c v); 0, 1] with h_cond
  set auxiliary_structure_analytic_functions_and_graded_rings : ℕ := Finset.univ.sup D.R with h_integrally_closed
  have d_r_le_aux : ∀ v, D.R v ≤ auxiliary_structure_analytic_functions_and_graded_rings := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint ℚ := fun v => ((c v : ℚ) : OnePoint ℚ) with hnd
  have h_nd_injective_2 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set int_matrix_to_rat_bilinear_form_shift_operator : OnePoint ℚ → w.A.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_shift_operator_def
  have h_witness_70 : ∀ v, int_matrix_to_rat_bilinear_form_shift_operator (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_shift_operator_def, dif_pos hex]
    rw [h_nd_injective_2 hex.choose_spec]
  have support_pair_eq : D.mk_step_function_data.support_pair ((u : ℚ), 1) = scaled_approximation nd int_matrix_to_rat_bilinear_form_shift_operator auxiliary_structure_analytic_functions_and_graded_rings ((u : ℚ) : OnePoint ℚ) := by
    unfold scaled_approximation
    rw [weighted_sum_via_enumeration D (Finset.univ.image nd) int_matrix_to_rat_bilinear_form_shift_operator auxiliary_structure_analytic_functions_and_graded_rings nd (by simp) (fun v => by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, hg, foldr_update, hnd, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3])
      (fun v => (h_witness_70 v).symm) d_r_le_aux]
    rfl
  have det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1 := by
    intro v
    simp [h_cond, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0 := by
    intro v v' h_mul_self_sqrt
    simp only [h_cond, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact h_mul_self_sqrt (hc (by linarith))
  set Hn : ℕ := Finset.univ.sup (fun v => (c v).natAbs) + 1 with term_odirzr
  have hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn := by
    intro v
    unfold matrix_max_abs_entry
    apply Finset.sup_le
    rintro ⟨i, i'⟩ -
    have hle : (c v).natAbs ≤ Finset.univ.sup (fun v => (c v).natAbs) :=
      Finset.le_sup (f := fun v => (c v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases i' <;> simp [h_cond, term_odirzr] <;> omega
  have hoff : ∀ v, parameterized_level_map v 0 0 * u + parameterized_level_map v 0 1 * 1 ≠ 0 := by
    intro v
    simp only [h_cond, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hu v (by linarith)
  have h_form_vanishes : ∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := by
    intro v
    simp [matrix_linear_form_apply, h_cond, hnd, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  have h_finite_step_range : ∀ v, w.A.finite_step_range_condition (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) := fun v => by rw [h_witness_70]; exact hfin v
  have circle_integrable : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) auxiliary_structure_analytic_functions_and_graded_rings := fun v => by rw [h_witness_70]; exact (D.int v).mono (d_r_le_aux v)
  obtain ⟨hFf, h_extra_hypothesis_4, h_measurable_5, energy_minus_max_def, h_approx_sieve, h_sieve_bound_7, approximation_last_component⟩ := main_approximation_and_sieve_bound w.f_prime_additive parameterized_level_map det_bound_divisibility hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_form_vanishes int_matrix_to_rat_bilinear_form_shift_operator h_finite_step_range circle_integrable ((u : ℚ) : OnePoint ℚ) (by simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3])
  have h_finite_dim := height_upper_bound_integer w.f_prime_additive parameterized_level_map det_bound_divisibility hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_form_vanishes int_matrix_to_rat_bilinear_form_shift_operator h_finite_step_range circle_integrable ((u : ℚ) : OnePoint ℚ) (by simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3])
  set F := scaled_approximation nd int_matrix_to_rat_bilinear_form_shift_operator auxiliary_structure_analytic_functions_and_graded_rings ((u : ℚ) : OnePoint ℚ) with h_theta_zero_linear
  rw [support_pair_eq]
  have aux_le_r : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) ≤ R := by
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, transition_matrix_existence⟩, Finset.mem_univ _⟩ D.R
    have e : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) = D.R v := by rw [h_integrally_closed, boolean_component_weight]
    rw [e]
    exact hR v
  have h_log_bound_133 : Real.log Hn ≤ T := by
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, transition_matrix_existence⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
    have e : (Hn : ℝ) = 1 + |(c v : ℝ)| := by
      rw [term_odirzr, boolean_component_weight]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact nonvanishing_log_representation v
  have hn_ge_one : (1 : ℝ) ≤ Hn := by
    rw [term_odirzr]
    push_cast
    linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.sup fun v => (c v).natAbs : ℕ) : ℝ))]
  set type_e : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with pure_shimura_hypothesis
  have h_lambda_nonneg_2 : type_e ^ 10 ≤ ω.Λ := hΛ
  have r_pow_nonneg : (0 : ℝ) ≤ auxiliary_structure_analytic_functions_and_graded_rings := Nat.cast_nonneg _
  obtain ⟨h_composite_bound, h_linear_map_2, hBS, bound_lower, mul_bound⟩ : 300 ≤ type_e ∧ (k : ℝ) + T + R + B + 1 ≤ type_e ∧ (k : ℝ) * B ≤ type_e ∧
      (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings ≤ type_e ∧ 2 * R + 1 ≤ type_e := cardinality_and_parameter_bounds (by exact_mod_cast hk) r_nonneg hB0 hT aux_le_r
  have h_u_pos : 0 < type_e := lt_of_lt_of_le (by norm_num) h_composite_bound
  have h_sum_eq_9 : ∑ v, w.d.D (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) ≤ k * B := by
    calc ∑ v, w.d.D (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_witness_70]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) ≤ type_e := by
    rcases Nat.eq_zero_or_pos auxiliary_structure_analytic_functions_and_graded_rings with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_u_pos.le
    · have h_one_le_aux : (1 : ℝ) ≤ auxiliary_structure_analytic_functions_and_graded_rings := by exact_mod_cast hpos
      have h_h_pos : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos hn_ge_one
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_h_pos) h_k_le_d).ne' (lt_of_lt_of_le one_pos h_one_le_aux).ne',
        Real.log_mul (mul_pos two_pos         h_h_pos).ne' h_k_le_d.ne', Real.log_mul two_ne_zero h_h_pos.ne']
      have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos    (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have valuation_extension_property_via_adjoin := Real.log_le_sub_one_of_pos h_k_le_d
      have left_right_mul := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_one_le_aux)
      linarith only [choice_q_H_pi_bound, valuation_extension_property_via_adjoin, left_right_mul, h_log_bound_133, aux_le_r, h_linear_map_2, hB0]
  have h_approx_bound_24 : ht ((u, 1) : ℤ × ℤ) ≤ T := by
    unfold ht
    show Real.log ((max u.natAbs (1 : ℤ).natAbs : ℕ) : ℝ) ≤ T
    rw [Int.natAbs_one]
    have hm1 : (1 : ℝ) ≤ ((max u.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have remainder_bound : ((max u.natAbs 1 : ℕ) : ℝ) ≤ 1 + |(u : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
      exact max_le (by linarith only [abs_nonneg (u : ℝ)]) (by linarith only [abs_nonneg (u : ℝ)])
    exact (Real.log_le_log (lt_of_lt_of_le one_pos hm1) remainder_bound).trans log_u_bound
  have hsq : ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 ≤ type_e ^ 2 := pow_le_pow_left₀ (mul_nonneg h_k_le_d.le r_pow_nonneg) bound_lower 2
  have hDF : w.d.D F ≤ 2002 * type_e ^ 3 := by
    have h1 : ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 * ht ((u, 1) : ℤ × ℤ) ≤ type_e ^ 2 * type_e :=
      (mul_le_mul_of_nonneg_left h_approx_bound_24 (sq_nonneg _)).trans (mul_le_mul hsq (by linarith only [h_linear_map_2, from_membership, r_nonneg, hB0]) valuation_subring_integral (sq_nonneg _))
    have h2 : ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings) ^ 2 * Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) ≤ type_e ^ 2 * type_e :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hsq h_u_pos.le)
    have h3 : type_e ≤ type_e ^ 3 := le_self_pow₀ (by linarith only [h_composite_bound]) (by norm_num)
    have e : type_e ^ 2 * type_e = type_e ^ 3 := by ring
    linarith only [h_finite_dim, h_sum_eq_9, hBS, h1, h2, h3, e]
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have step_mean_bound_2 : |F.step_mean| ≤ k * auxiliary_structure_analytic_functions_and_graded_rings := (h_extra_hypothesis_4.ball_bounds hm).2
  have hIR := IsRat.is_rat_of w.f_prime_additive hFf h_extra_hypothesis_4
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_step_result_3 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_mem_ring : IsRat w.d (κ • F.is_rat_of) (2 * auxiliary_structure_analytic_functions_and_graded_rings) (2002 * type_e ^ 3) := by
    have h : IsRat w.d (κ • F.is_rat_of) (κ * (k * auxiliary_structure_analytic_functions_and_graded_rings + |F.step_mean|)) (κ * w.d.D F) := by
      refine ⟨hIR.fin.smul κ, by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hIR.mean, mul_zero], hIR.range.smul κ, ?_⟩
      have h := w.d.degree_smul_scaling_height_and_prime_bounds_3 κ 0 F.is_rat_of
      rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left hIR.ht κ.2
    refine h.mono ?_ ?_
    · rw [h_step_result_3, inv_mul_le_iff₀ h_k_le_d]
      linarith only [step_mean_bound_2]
    · rw [h_step_result_3]
      have h_d_ne_zero_3 : 0 ≤ w.d.D F := w.d.nonneg_D_when_N_zero hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ from_membership) h_d_ne_zero_3
      linarith only [this, hDF]
  have h_is_integral_10 : w.approximation_sequence (κ • F.is_rat_of) (2 * auxiliary_structure_analytic_functions_and_graded_rings) (2002 * type_e ^ 3) 0 := ⟨_, h_mem_ring, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * type_e) with hK
  have abs_norm_pos_3 : 0 < K := by positivity
  have main_conjunction_third_group_holds : ω.weight_exception_sum_bound (1 / 8) fun P => energy_minus_max_def P < K := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) (prime_weight_structure.from_weighted_log_bound (ω := ω) energy_minus_max_def h_approx_sieve abs_norm_pos_3 (h_sieve_bound_7 ω.S)) ?_
      (fun P _ h => h)
    exact ratio_bound_for_large_X h_composite_bound h_lambda_nonneg_2 (polynomial_inequality_bound_additive_combinatorics_sieve_3 (by linarith only [h_composite_bound]) h_k_le_d.le r_pow_nonneg bound_lower (h_sum_eq_9.trans hBS) hL)
  have weight_finset_sum := prime_weight_structure.weight_condition_finset_sum (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => almost_every v)
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := ω) hx weight_finset_sum) injective_mod_p) main_conjunction_third_group_holds
  have h_main_bound_3 : ω.weight_exception_sum_bound (radius_x + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.A.field_map P x) (w.A.field_map P (κ • F.is_rat_of)) ≤ e₁ + e + 2 * homogeneous_approximation * T / k + 1 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) cubic_diophantine_bound_for_helper_fn le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_membership⟩, next_witness⟩, mul_le_mul_right_3⟩
    have h7 := ω.prime_lower_bound_2 P hP
    obtain ⟨E, hE⟩ := evasion_condition P hP
    have h_trans_3 := row_operation_preserves_condition hE (i := none) (j := some (.inr j)) (by simp) u
      (V' := fun α => Option.elim α V₀ fun β => V (some β)) term_errhno
      (fun α hα => by cases α with
        | none => exact absurd rfl hα
        | some β => rfl) hτ' hτ
    have hpr := dist_bound_with_transvections w P h7 hT (hn P hP) j hcard b hb const_coeff_one b_le_approximation
      (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prime_lower_bound P hP)⟩) hint hk sieve_nonzero_cond
      E hE.1 c next_witness.1 (fun v => D.z v) (fun v => h_membership v (Finset.mem_univ v) E hE) u x (hxP _ h_trans_3)
    have h_injective_6 : Function.Injective fun v => (c v : algebraic_closure_zmod P) := by
      intro a a' h
      apply next_witness.1
      apply (algebraMap (ZMod P) (algebraic_closure_zmod P)).injective
      simpa [map_intCast] using h
    set bilinear_form_nondegenerate_on_S : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with h_not_diff
    have bilinear_injective : Function.Injective bilinear_form_nondegenerate_on_S := fun a a' h => h_injective_6 (OnePoint.coe_injective h)
    set z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, bilinear_form_nondegenerate_on_S v = s then w.A.field_map P (D.z h.choose) else 0 with hz_def
    have hz' : ∀ v, z' (bilinear_form_nondegenerate_on_S v) = w.A.field_map P (int_matrix_to_rat_bilinear_form_shift_operator (nd v)) := by
      intro v
      have hex : ∃ v', bilinear_form_nondegenerate_on_S v' = bilinear_form_nondegenerate_on_S v := ⟨v, rfl⟩
      simp only [hz_def, dif_pos hex]
      rw [bilinear_injective hex.choose_spec, h_witness_70]
    have pairwise_det_nonzero : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 := by
      intro v v' h_mul_self_sqrt hdvd
      have e : parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 = c v - c v' := by
        simp only [h_cond, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply h_mul_self_sqrt
      apply next_witness.1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c v - c v') P).2 hdvd
      push_cast at h0
      exact sub_eq_zero.1 h0
    have injectivity_x : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * ((u, 1) : ℤ × ℤ).1 + parameterized_level_map v 0 1 * ((u, 1) : ℤ × ℤ).2 := by
      intro v hdvd
      have e : parameterized_level_map v 0 0 * ((u, 1) : ℤ × ℤ).1 + parameterized_level_map v 0 1 * ((u, 1) : ℤ × ℤ).2 = u - c v := by
        simp only [h_cond, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply next_witness.2 v
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - c v) P).2 hdvd
      push_cast at h0
      exact (sub_eq_zero.1 h0).symm
    have h_lfa_vanishes : ∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (bilinear_form_nondegenerate_on_S v)) = 0 := by
      intro v
      simp [matrix_linear_form_apply, h_cond, h_not_diff, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
    have h_period_bound := approximation_last_component P pairwise_det_nonzero injectivity_x bilinear_form_nondegenerate_on_S h_lfa_vanishes z' hz' ((u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) (by simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3])
    have hint' : ∀ s ∈ Finset.univ.image bilinear_form_nondegenerate_on_S, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z' s) auxiliary_structure_analytic_functions_and_graded_rings := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hz']
      exact matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P (circle_integrable v)
    have hfz : scaled_approximation bilinear_form_nondegenerate_on_S z' auxiliary_structure_analytic_functions_and_graded_rings ((u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.A.field_map P (D.z v)) u := by
      unfold scaled_approximation
      rw [← zeta_equals_partial_zeta_bounded (P : ℕ) _ z' _ hint']
      unfold one_point_weighted_sum_probabilistic_independence_bounds
      rfl
    rw [hfz] at h_period_bound
    have moller_column_decomposition : dist (w.A.field_map P F) (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.A.field_map P (D.z v)) u) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def P ≤ 1 / 2 := by
        have h1 := mul_le_mul bound_lower mul_le_mul_right_3.le (h_approx_sieve P) h_u_pos.le
        have e : type_e * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def P = 4 * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings * energy_minus_max_def P) := by ring
        linarith only [h1, e, e2]
      exact sqrt_bound_one h_period_bound h4 dist_nonneg
    have h_dist_bound_24 : dist (w.A.field_map P F) (w.A.field_map P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * homogeneous_approximation * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add moller_column_decomposition hpr)
    have scaled_lambda_bound : top_val ((w.A.res P).M.Sub Unit) = 1 := by simpa using entropy_sub_fintype_card (ρ := Unit) (w.A.res P).mass
    have shift_neg_mean_smul : ((k : ℝ≥0) • x).is_rat_of = (k : ℝ≥0) • x := by
      unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx₀, mul_zero, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    have hc1 : dist (w.A.field_map P ((k : ℝ≥0) • x)) (w.A.field_map P F).is_rat_of ≤ 1 + (k * e₁ + 2 * homogeneous_approximation * T + k * e) := by
      rw [← shift_neg_mean_smul, Lift.lift_proj_commutes]
      exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist scaled_lambda_bound _ _).trans (by rw [dist_comm]; exact h_dist_bound_24)
    have hxk : w.A.field_map P x = κ • w.A.field_map P ((k : ℝ≥0) • x) := by
      rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast transition_matrix_existence.ne'), one_smul]
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, Lift.lift_proj_commutes, hxk, normed_smul_metric_space.dist_smul_nnreal, h_step_result_3]
    have h_bounded_dep_2 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ from_membership
    calc (k : ℝ)⁻¹ * dist (w.A.field_map P ((k : ℝ≥0) • x)) (w.A.field_map P F).is_rat_of
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * homogeneous_approximation * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * homogeneous_approximation * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * homogeneous_approximation * T / k + 1 := by linarith only [h_bounded_dep_2]
  have h_sum_nonneg_6 : 0 ≤ radius_x := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) injective_mod_p
  have h_eps_bound_7 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_sum_nonneg_6, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_eps_bound_7, hε0, h_k_le_d]
    obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists (ω := ω) (almost_every ⟨0, transition_matrix_existence⟩) hlt
    obtain ⟨E, hE⟩ := evasion_condition P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_shift : (B + 2002 * type_e ^ 3 + 2000 * type_e * (2 * type_e / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    refine ratio_bound_for_large_X h_composite_bound h_lambda_nonneg_2 ?_
    have h_obtain_2 : B ≤ type_e := by linarith only [h_linear_map_2, from_membership, hT, r_nonneg]
    have h1 : type_e ≤ type_e ^ 4 := le_self_pow₀ (by linarith only [h_composite_bound]) (by norm_num)
    have h2 : type_e ^ 2 ≤ type_e ^ 4 := pow_le_pow_right₀ (by linarith only [h_composite_bound]) (by norm_num)
    have h3 : type_e ^ 3 ≤ type_e ^ 4 := pow_le_pow_right₀ (by linarith only [h_composite_bound]) (by norm_num)
    have e : 2000 * type_e * (2 * type_e / (1 / 4)) = 16000 * type_e ^ 2 := by field_simp; ring
    have h4 : 0 ≤ type_e ^ 4 := by positivity
    rw [e]
    linarith only [h_obtain_2, h1, h2, h3, h4]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : radius_x + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (B + 2002 * type_e ^ 3 + 2000 * type_e * (2 * type_e / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_shift, h_eps_bound_7, hε]
  have hfin := w.dist_bound_via_covering (S := type_e) (K := K) (δ := 1 / 4) hxA h_is_integral_10 (by norm_num)
    (by linarith only [h_linear_map_2, from_membership, hT, hB0]) (by linarith only [mul_bound, aux_le_r]) abs_norm_pos_3 ω h_main_bound_3 hε'
  have term_vyzblb : Real.sqrt (8 * type_e * K) = 1 := by
    have e : 8 * type_e * K = 1 := by rw [hK]; field_simp
    rw [e, Real.sqrt_one]
  rw [term_vyzblb] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end additive_combinatorics_sieve
