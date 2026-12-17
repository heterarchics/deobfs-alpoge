module

public import Proofs.sieve_height_bound
public import Proofs.large_sieve_inequality
public import Proofs.additive_combinatorics_sieve_16
public import Proofs.cone_update_independence
public import Proofs.integral_support_sieve
public import Proofs.rational_approximation_bounds_5
public import Proofs.local_approx_constraints
public import Proofs.locality_entropy_bound

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations
variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → product_finite_type → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

private theorem existence_of_lattice_point_near_scaled {T homogeneous_approximation lo : ℝ} (hT : 100 ≤ T) (homogeneous_approx_bound : 100 ≤ homogeneous_approximation) (hlo : 1 ≤ lo)
    (h_exp_le_3 : lo ≤ homogeneous_approximation) {Γ : Type} {Y : product_finite_type → Γ} (hY : Loc Y) (hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H Y ≤ 2 * T) :
    ∃ x' : w.A.M.F, w.A.finite_step_range_condition x' ∧ is_step_function_matrix_step_filtration_foundations x' (ceiling_w_squared_T_squared homogeneous_approximation T) ∧
      dist x' (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y) ≤ 3 ∧ w.d.D x' ≤ 2000 * homogeneous_approximation * (2 * T + 1) ∧
      norm_from_origin x' ≤ homogeneous_approximation * √(2 * T) + 3 ∧ ∀ P, dist (w.A.field_map P x') (lo.toNNReal • kernel_quotient_path_construction (w.A.res P) Y) ≤ 3 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have pfaffian_as_determinant_of_submatrix : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith
  have h_apply_3 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Y ≤ √(2 * T) ^ 2 := by rw [pfaffian_as_determinant_of_submatrix]; exact hH
  have h_s_gt : 0 < √(2 * T) * lo := by positivity
  have nonvanishing_log_representation : Real.log (√(2 * T) * lo) ≤ √(2 * T) * lo - 1 := Real.log_le_sub_one_of_pos h_s_gt
  have hceil : homogeneous_approximation ^ 2 * T ^ 2 ≤ (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) := Nat.le_ceil _
  have hR₀ : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) + 3 ≤ (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) := by
    have h1 : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) ≤ lo * 20 * √(2 * T) * (√(2 * T) * lo) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have h2 : lo * 20 * √(2 * T) * (√(2 * T) * lo) = 40 * lo ^ 2 * T := by nlinarith
    have h3 : lo ^ 2 ≤ homogeneous_approximation ^ 2 := by nlinarith
    have h4 : 40 * homogeneous_approximation ^ 2 * T + 3 ≤ homogeneous_approximation ^ 2 * T ^ 2 := by
      have h_indep_family_2 : 40 * T + 1 ≤ T ^ 2 := by nlinarith
      have etale_lifting_3 : 3 ≤ homogeneous_approximation ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h_indep_family_2 (sq_nonneg homogeneous_approximation)
      nlinarith
    nlinarith
  obtain ⟨y, hyf, hyI, h_approx_growth, h_directed, h_y_exists_4⟩ :=
    approximation_with_local_constraints (A := w.A) (d := w.d) w.f_prime_additive hY hσ h_apply_3 hlo hR₀
  have h_lo_nonneg_2 : (lo.toNNReal : ℝ) = lo := Real.coe_toNNReal _ (by linarith)
  refine ⟨y, hyf, hyI, h_directed, ?_, ?_, h_y_exists_4⟩
  · have h_mul_le_26 : √(2 * T) + 1 ≤ 2 * T := by nlinarith
    have : lo * √(2 * T) + lo + 1 ≤ homogeneous_approximation * (2 * T + 1) := by nlinarith
    nlinarith
  · have hn : norm_from_origin (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y) ≤ homogeneous_approximation * √(2 * T) := by
      rw [normed_smul_metric_space.norm_smul_nnreal, h_lo_nonneg_2]
      have hF : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y) ^ 2 = entropy_decomposition_determinant.probabilistic_independence_bounds.H Y := norm_sq_W_eq_H hY
      have hF0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y) := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
      have hFs : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y) ≤ √(2 * T) := by
        rw [← Real.sqrt_sq hF0]
        exact Real.sqrt_le_sqrt (by rw [hF]; exact hH)
      exact mul_le_mul h_exp_le_3 hFs hF0 (by linarith)
    have distance_triangle_ineq := dist_triangle y (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y) 0
    simp only [norm_from_origin] at distance_triangle_ineq hn ⊢
    linarith

private theorem exists_matrix_with_log_bound {m : ℕ} (hensel_lift_main : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (cs : Fin m → ℤ) (hg : ∀ v, hensel_lift_main.g v = foldr_update (cs v))
    (hfin : ∀ v, w.A.finite_step_range_condition (hensel_lift_main.z v)) {T : ℝ} (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A m, E.tomatrix_step_function_data_structure = hensel_lift_main ∧ (∀ v, E.parameterized_level_map v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let parameterized_level_map : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let derivation_height_bounds_2 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.mk hensel_lift_main parameterized_level_map ?_ ?_ hfin derivation_height_bounds_2 ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [parameterized_level_map, foldr_update, matrix_map_int_to_ring]
  · intro v
    simp [parameterized_level_map, Matrix.det_fin_two]
  · intro v
    unfold matrix_max_abs_entry
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have boolean_component_weight : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [parameterized_level_map] <;> omega
  · simp [derivation_height_bounds_2]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | kernel_nonzero_2
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero_2 (fun v => (cs v).natAbs)
      rw [boolean_component_weight]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact nonvanishing_log_representation v

private theorem ratio_bound_under_height_and_size_constraints {m k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A m) (hm : m ≤ k + 1) {R B T : ℝ} {ω : prime_weight_structure}
    (hT : 100 ≤ T) (hR1 : 1 ≤ R) (mul_inv_cancel_2 : ∀ v, (E.R v : ℝ) ≤ R) (h_etale_chart : ∀ v, w.d.D (E.z v) ≤ B + 2000 * R * (2 * T + 1))
    (hB : 0 ≤ B) (hH : 1 ≤ E.H) (log_bound_30 : Real.log E.H ≤ T ^ 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) : 2 * field_energy_function w.d E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R + B + T + 100 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * Y := ⟨_, rfl⟩
  rw [← hY, ← hX] at hΛ
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have y_ge_hundred : 100 ≤ Y := by linarith
  have hYX : Y ≤ X := by rw [hX]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have lower_bound_x : 100 ≤ X := by linarith
  have h_pos_x : 0 < X := by linarith
  have hm' : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have k_le_x_pow_nine : (k : ℝ) + 1 ≤ X := by
    calc (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      _ ≤ ((k : ℝ) + 2) * Y := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = X := hX.symm
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ E.total_rank_sum := Nat.cast_nonneg _
  have total_rank_sum_eq_2 : (E.total_rank_sum : ℝ) = ∑ v, (E.R v : ℝ) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
  have h_matrix_eq : (E.total_rank_sum : ℝ) ≤ X := by
    calc (E.total_rank_sum : ℝ) = ∑ v, (E.R v : ℝ) := total_rank_sum_eq_2
      _ ≤ ∑ _v : Fin m, R := Finset.sum_le_sum fun v _ => mul_inv_cancel_2 v
      _ = m * R := by simp
      _ ≤ ((k : ℝ) + 1) * Y := mul_le_mul hm' (by linarith) (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 2) * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hc0 : 0 ≤ B + 2000 * R * (2 * T + 1) := by positivity
  have linear_bound : B + 2000 * R * (2 * T + 1) ≤ Y ^ 4 := by
    have hTY : 2 * T + 1 ≤ 3 * Y := by linarith
    have h1 : 2000 * R * (2 * T + 1) ≤ 2000 * Y * (3 * Y) :=
      mul_le_mul (by linarith) hTY (by linarith) (by positivity)
    have h3 : (10000 : ℝ) ≤ Y ^ 2 := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) y_ge_hundred 2
    have h_le_y_prime : Y ≤ Y ^ 2 := by rw [_root_.sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h5 : 10000 * Y ^ 2 ≤ Y ^ 4 := by
      have h2 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have reduction_coordinate_height_dichotomy : 2000 * Y * (3 * Y) = 6000 * Y ^ 2 := by ring
    linarith
  have h_sum_sieve : ∑ v, w.d.D (E.z v) ≤ X ^ 5 := by
    calc ∑ v, w.d.D (E.z v) ≤ ∑ _v : Fin m, (B + 2000 * R * (2 * T + 1)) :=
          Finset.sum_le_sum fun v _ => h_etale_chart v
      _ = m * (B + 2000 * R * (2 * T + 1)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ X * Y ^ 4 := mul_le_mul (hm'.trans k_le_x_pow_nine) linear_bound hc0 (by linarith)
      _ ≤ X * X ^ 4 := by gcongr
      _ = X ^ 5 := by ring
  have h_idempotent_eq : 100 * X ≤ X ^ 2 := by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right lower_bound_x h_pos_x.le
  have h_logb_mul_log : 2000 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ 2000 * (E.total_rank_sum : ℝ) ^ 2 * (2 * X ^ 2) := by
    rcases Nat.eq_zero_or_pos E.total_rank_sum with h0 | hpos
    · simp [h0]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (1 : ℝ) ≤ E.total_rank_sum := by exact_mod_cast hpos
      have h_apply_3 : (1 : ℝ) ≤ E.H := by exact_mod_cast hH
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by linarith)),
        Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      have choice_q_H_pi_bound := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have lR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E.total_rank_sum by linarith)
      have iterated_tower_bounds_2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hinner : ∑ v, w.d.D (E.z v) + 2000 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ X ^ 6 := by
    have h_rank_sum_ge_two : (E.total_rank_sum : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h_rank_sum_ne_zero h_matrix_eq 2
    have h4 : 2000 * (E.total_rank_sum : ℝ) ^ 2 * (2 * X ^ 2) ≤ 4000 * X ^ 4 := by
      calc 2000 * (E.total_rank_sum : ℝ) ^ 2 * (2 * X ^ 2) = 4000 * ((E.total_rank_sum : ℝ) ^ 2 * X ^ 2) := by ring
        _ ≤ 4000 * (X ^ 2 * X ^ 2) := by gcongr
        _ = 4000 * X ^ 4 := by ring
    have reduction_coordinate_height_dichotomy : X ^ 5 + 4000 * X ^ 4 ≤ X ^ 6 := by
      have h7 : X + 4000 ≤ X ^ 2 := by linarith
      calc X ^ 5 + 4000 * X ^ 4 = X ^ 4 * (X + 4000) := by ring
        _ ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = X ^ 6 := by ring
    linarith
  have h_extra_28 : field_energy_function w.d E ≤ 2 * X ^ 7 := by
    unfold field_energy_function
    calc 2 * (E.total_rank_sum : ℝ) * (∑ v, w.d.D (E.z v) + 2000 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum))
        ≤ 2 * (E.total_rank_sum : ℝ) * X ^ 6 := by gcongr
      _ ≤ 2 * X * X ^ 6 := by gcongr
      _ = 2 * X ^ 7 := by ring
  have pow_pos_2 : 0 < X ^ 80 := by positivity
  have h_lambda_pos : 0 < ω.Λ := lt_of_lt_of_le pow_pos_2 hΛ
  rw [div_le_iff₀ h_lambda_pos]
  have h_pos_le : 16 ≤ X ^ 73 := by
    calc (16 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 73 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_iterate_le_3 : 0 ≤ X ^ 7 := by positivity
  have pow_k_eq_16 : X ^ 7 * 16 ≤ X ^ 80 := by
    calc X ^ 7 * 16 ≤ X ^ 7 * X ^ 73 := mul_le_mul_of_nonneg_left h_pos_le h_iterate_le_3
      _ = X ^ 80 := by ring
  linarith

attribute [-instance] entropy_decomposition_determinant.measure_minkowski_constructions.instFactPrimeValNat_proofs entropy_decomposition_determinant.measure_minkowski_constructions.instNeZeroNatHPowValPrime_proofs

theorem main_existence_and_optimality_theorem (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ homogeneous_approximation) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation) (he₁ : e₁ ≤ homogeneous_approximation)
    (approx_bound_2 : homogeneous_approximation ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (hc : Function.Injective c) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : product_finite_type → ZMod N) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp)
    (h_norm_le_t : uniform_random_variable fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal_2 : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T) (poly_inequality : V none = lift_vec_to_O X)
    (v_bound_2 : ∀ a, measurable_wrt (V (some (.inl a))) T₀) (hV₁ : ∀ b', measurable_wrt (V (some (.inr b'))) T₁) (v' : ℤ) (h_v_prime : Real.log (1 + |(v' : ℝ)|) ≤ T ^ 2)
    (hv' : ω.weight_exception_sum_bound ε fun P => ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (h_discrepancy_bound : probability_x (fun ω => lift_vec_to_O (shift_label X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ lift_vec_to_O X ω + v' * V (some (.inr j)) ω) ≤ tau_val) :
    ∃ x' : w.A.M.F, w.A.finite_step_range_condition x' ∧ is_step_function_matrix_step_filtration_foundations x' (ceiling_w_squared_T_squared homogeneous_approximation T) ∧
      dist x' (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (shift_label X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3 ∧
      norm_from_origin x' ^ 2 ≤ error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ derivation_structure_standard_etale_charts : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ v : Fin k, derivation_structure_standard_etale_charts.g v.castSucc = D.g v) →
        (∀ v : Fin k, derivation_structure_standard_etale_charts.z v.castSucc = D.z v) → (∀ v : Fin k, derivation_structure_standard_etale_charts.R v.castSucc = D.R v) →
        derivation_structure_standard_etale_charts.g (Fin.last k) = foldr_update v' → derivation_structure_standard_etale_charts.z (Fin.last k) = x' → derivation_structure_standard_etale_charts.R (Fin.last k) = ceiling_w_squared_T_squared homogeneous_approximation T →
        2 * k * lo * (single_weight_integral_sum n (b none) + sum_additive_combinatorics_sieve_3 n (fun a : σ₀ => b (some (.inl a)))) -
            error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          norm_from_origin (derivation_structure_standard_etale_charts.mk_step_function_data.support_pair (0, 1)) ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
  classical
  generalize four_k_eq : ((k : ℝ) + 2) * (R + B + T + 100) = set_mapped_x at hΛ
  set Y : product_finite_type → ZMod N × witt_vector_root_data := fun ω => (shift_label X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with h_y_def_4
  obtain ⟨valuation_geometric_cond, h_third_component_3⟩ := energy_difference_inequality_2.locality_preservation_and_entropy_bound (by linarith only [hT]) X T₀ T₁ h_norm_le_t
    (fun ω => v' * V (some (.inr j)) ω) ((hV _).comp fun t => v' * t) hN h_diff_in_ideal_2
  obtain ⟨x', h_witness_33, h_approx_point, h_tuple_component_2, h_fourth_component_3, h_aux_property_2, h_last_component_16⟩ :=
    existence_of_lattice_point_near_scaled w hT homogeneous_approx_bound hlo (hlh.trans hhi) valuation_geometric_cond h_third_component_3
  have hgk_component : (5 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have epsilon_minus_one_mem : ε < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul hgk_component h (by norm_num) (by linarith only [hgk_component])
    linarith only [this, hε]
  have he₀ : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (almost_every ⟨0, by omega⟩) epsilon_minus_one_mem
    obtain ⟨E, hE⟩ := evasion_condition P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_red : norm_from_origin x' ^ 2 ≤ error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h_mul_le_26 : √(2 * T) ≤ T := by
      rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
    have hA1 : 1 ≤ homogeneous_approximation * T := by nlinarith only [hT, homogeneous_approx_bound]
    have h1 : norm_from_origin x' ≤ homogeneous_approximation * T + 3 := by
      have := mul_le_mul_of_nonneg_left h_mul_le_26 (by linarith only [homogeneous_approx_bound] : (0 : ℝ) ≤ homogeneous_approximation)
      linarith only [h_aux_property_2, this]
    have h2 : norm_from_origin x' ^ 2 ≤ (homogeneous_approximation * T + 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 x') h1 2
    have hf : 0 ≤ entropy_growth_bound (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * tau_val) (3 * T ^ 2) := Real.sqrt_nonneg _
    have k_j_bound : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [this]
    have e1 : (homogeneous_approximation * T) ^ 2 ≤ error_term_bound_additive_combinatorics_sieve homogeneous_approximation T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
      unfold error_term_bound_additive_combinatorics_sieve
      have iterated_tower_bounds_2 : (1 : ℝ) ≤ 10 ^ 4 * T ^ 2 := by nlinarith only [hT]
      have hkf : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 * entropy_growth_bound (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * tau_val) (3 * T ^ 2) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hf
        linarith only [this]
      have h3 := one_le_mul_of_one_le_of_one_le iterated_tower_bounds_2 hkf
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ homogeneous_approximation ^ 2 * T ^ 2)
      have e : (homogeneous_approximation * T) ^ 2 = homogeneous_approximation ^ 2 * T ^ 2 * 1 := by ring
      rw [e]
      refine h4.trans (le_of_eq ?_)
      ring
    have e2 : 6 * (homogeneous_approximation * T) + 9 ≤ 100 * k ^ 2 * (e₁ + 3) * homogeneous_approximation * T := by
      have h5 := mul_le_mul k_j_bound (by linarith only [he₀] : (3 : ℝ) ≤ e₁ + 3) (by norm_num) (by positivity)
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right h5 (by linarith only [hA1] : (0 : ℝ) ≤ homogeneous_approximation * T)
      have e : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T = 100 * ((k : ℝ) ^ 2 * (e₁ + 3) * (homogeneous_approximation * T)) := by ring
      rw [e]
      linarith only [reduction_coordinate_height_dichotomy, hA1]
    have h7 : 0 ≤ 10 * homogeneous_approximation ^ 2 * T := by positivity
    have eval_rename_sum_inr_eq_aeval_map : (homogeneous_approximation * T + 3) ^ 2 = (homogeneous_approximation * T) ^ 2 + 6 * (homogeneous_approximation * T) + 9 := by ring
    unfold error_bound_expression_additive_combinatorics_sieve
    linarith only [h2, e1, e2, eval_rename_sum_inr_eq_aeval_map, h7]
  refine ⟨x', h_witness_33, h_approx_point, h_tuple_component_2, h_red, ?_⟩
  intro derivation_structure_standard_etale_charts coeff_eval_eq evaluation_degree_bound_weighted_homogeneity_evaluation_integral mul_inv_cancel_2 hgl h_eval_vanishes radius_bound
  set cauchy_schwarz_conj_dot : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c v' with hcs'
  have h_support_le_iter : ∀ v, derivation_structure_standard_etale_charts.g v = foldr_update (cauchy_schwarz_conj_dot v) := fun v =>
    Fin.lastCases (by simp [hcs', hgl]) (fun v => by simp [hcs', coeff_eval_eq, hg]) v
  have valuation_subring_cond_3 : ∀ v, w.A.finite_step_range_condition (derivation_structure_standard_etale_charts.z v) := fun v =>
    Fin.lastCases (by simpa [h_eval_vanishes] using h_witness_33) (fun v => by simpa [evaluation_degree_bound_weighted_homogeneity_evaluation_integral] using hfin v) v
  have log_place_lower_bound : ∀ v, Real.log (1 + |(cauchy_schwarz_conj_dot v : ℝ)|) ≤ T ^ 2 := fun v =>
    Fin.lastCases (by simpa [hcs'] using h_v_prime) (fun v => by simpa [hcs'] using nonvanishing_log_representation v) v
  have hB0 : 0 ≤ B := (entropy_structure.nonneg_D_when_N_zero w.d (hfin ⟨0, by omega⟩)).trans (hD _)
  have h_busemann_retraction_2 : homogeneous_approximation ^ 2 ≤ homogeneous_approximation ^ 2 * T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have term_dubdls : homogeneous_approximation ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by have : 0 ≤ homogeneous_approximation ^ 2 * T ^ 2 := by positivity
                         linarith
  have h_eval_result : ∀ v, (derivation_structure_standard_etale_charts.R v : ℝ) ≤ R := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [radius_bound]
      have := Nat.ceil_lt_add_one (show 0 ≤ homogeneous_approximation ^ 2 * T ^ 2 by positivity)
      unfold ceiling_w_squared_T_squared; linarith
    | cast v => rw [mul_inv_cancel_2]; exact hR v
  have h_witt_vector_eq : ∀ v, w.d.D (derivation_structure_standard_etale_charts.z v) ≤ B + 2000 * R * (2 * T + 1) := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [h_eval_vanishes]
      have : 2000 * homogeneous_approximation * (2 * T + 1) ≤ 2000 * R * (2 * T + 1) := by gcongr
      linarith
    | cast v =>
      rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
      have : 0 ≤ 2000 * R * (2 * T + 1) := by positivity
      linarith [hD v]
  obtain ⟨set_indicator_representation, h_eval_eq_5, h_lattice_component_2, h_lattice_prop, h_eisenstein_lattice⟩ := exists_matrix_with_log_bound w derivation_structure_standard_etale_charts cauchy_schwarz_conj_dot h_support_le_iter valuation_subring_cond_3 log_place_lower_bound
  obtain ⟨schwarz_lemma_monotonicity, h_e_eq_zero, h_obtained_cond3, -, -⟩ := exists_matrix_with_log_bound w D c hg hfin nonvanishing_log_representation
  have h_extra_28 := ratio_bound_under_height_and_size_constraints w set_indicator_representation le_rfl hT hR1 (fun v => by rw [← h_eval_eq_5] at h_eval_result; exact h_eval_result v)
    (fun v => by rw [← h_eval_eq_5] at h_witt_vector_eq; exact h_witt_vector_eq v) hB0 h_lattice_prop h_eisenstein_lattice (four_k_eq ▸ hΛ)
  have hct := large_sieve_inequality_additive_combinatorics_sieve_2 w.f_prime_additive ω set_indicator_representation
  have h_sieve_ineq := (large_sieve_inequality_additive_combinatorics_sieve_2 w.f_prime_additive ω schwarz_lemma_monotonicity).1
  have M2 := prime_weight_structure.weight_condition_finset_sum ω Finset.univ (fun _ => ε) (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => almost_every v)
  have h_ramsey_and := prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω injective_mod_p M2) hv') hct.2
  obtain ⟨P, hP, ⟨⟨hPc, h_prime_weight⟩, poly_nonvanishing⟩, last_component_13⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω h_ramsey_and (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ε + (k : ℝ) * ε + ε = ((k : ℝ) + 2) * ε := by ring
    linarith only [h_extra_28, hε, hs])
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_embedding_eq : ∀ u : ℤ, ((u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) ((u : ZMod P) : OnePoint (ZMod P)) :=
    fun u => (norm_transfer_and_onepoint_embedding.cast_commutes_with_map P u).symm
  have h_embedding_injective : Function.Injective (norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P c) := fun a a' h => by
    simp only [norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding, h_embedding_eq] at h
    exact hPc (OnePoint.coe_injective ((entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)).injective h))
  have embedding_neq : ∀ u, norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P c u ≠ ((v' : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := fun u h => by
    simp only [norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding, h_embedding_eq] at h
    exact poly_nonvanishing u (OnePoint.coe_injective ((entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)).injective h))
  have h_injective_12 : Function.Injective (energy_difference_inequality_2.extend_fin_to_one_point P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' =>
        simp only [energy_difference_inequality_2.extend_fin_to_one_point, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (embedding_neq u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last =>
        simp only [energy_difference_inequality_2.extend_fin_to_one_point, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (embedding_neq u)
      | cast u' => simp only [energy_difference_inequality_2.extend_fin_to_one_point, Fin.lastCases_castSucc] at h; rw [h_embedding_injective h]
  have extend_fin_to_one : ∀ v, energy_difference_inequality_2.extend_fin_to_one_point P c v' v = ((cauchy_schwarz_conj_dot v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [energy_difference_inequality_2.extend_fin_to_one_point, hcs']
    | cast u => simp [energy_difference_inequality_2.extend_fin_to_one_point, hcs', norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding]
  have embed_apply_zero : ∀ v, matrix_linear_form_apply (set_indicator_representation.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (energy_difference_inequality_2.extend_fin_to_one_point P c v' v)) = 0 := by
    intro v
    rw [extend_fin_to_one, h_lattice_component_2]
    simp [matrix_linear_form_apply, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  have h_comp_eq_empty : ∀ v, matrix_linear_form_apply (schwarz_lemma_monotonicity.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P c v)) = 0 := by
    intro v
    rw [h_obtained_cond3]
    simp [matrix_linear_form_apply, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding]
  obtain ⟨E, hE⟩ := evasion_condition P hP
  refine energy_difference_inequality_2.main_inequality_energy_difference w j b V c D P hP v' hT (hn P hP) hcard hb homogeneous_approx_bound b_le_approximation he₁ hsupp prime_lower_bound hint hk
    sieve_nonzero_cond hlo hlh hhi hV ⟨E, hE⟩ hτ tau_le_bound h_bound_11 he₀ hPc poly_nonvanishing (fun v => h_prime_weight v (Finset.mem_univ v)) X T₀ T₁ h_norm_le_t hN
    h_diff_in_ideal_2 h_one_le_norm poly_inequality v_bound_2 hV₁ h_discrepancy_bound x' (h_last_component_16 P) derivation_structure_standard_etale_charts evaluation_degree_bound_weighted_homogeneity_evaluation_integral h_eval_vanishes ?_ ?_
  · intro z hz
    have h := last_component_13 (energy_difference_inequality_2.extend_fin_to_one_point P c v') h_injective_12 embed_apply_zero z (fun v => by rw [hz v, ← h_eval_eq_5]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [matrix_step_filtration_foundations.matrix_step_function_data_structure.h, h_eval_eq_5] using h
  · intro z hz
    have h := h_sieve_ineq P (norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P c) h_embedding_injective h_comp_eq_empty z (fun v => by rw [hz v, ← h_e_eq_zero]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [matrix_step_filtration_foundations.matrix_step_function_data_structure.h, h_e_eq_zero] using h

end additive_combinatorics_sieve
