import Proofs.place_height_structures
import Proofs.place_sup_norm_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework


section Field
variable {F : Type} [Field F] [NumberField F]

theorem house_mul_le_prod_house_height_and_lattice_definitions_2 {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem matrix_det_house_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact house_mul_le_prod_house_height_and_lattice_definitions_2 _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem lagrange_interp_commutes_coe {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((eval_weighted_map y j : 𝓞 F) : F) = eval_weighted_map (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [eval_weighted_map, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem lagrange_interp_house_bound {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (eval_weighted_map y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold eval_weighted_map
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index_height_and_lattice_definitions j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index_height_and_lattice_definitions j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index_height_and_lattice_definitions j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := matrix_det_house_bound _ E fun b i => hE b _

end Field

theorem orthogonal_vector_height_bound (hMN : orthogonal_vector_proportionality) (h_transpose_commute : height_reduction_two_coordinates) (hP : two_element_gcd_decomposition) :
    auxiliary_element_exists factorial_bound_N_q_d_t_u := by
  intro N q d t u hN F _ _ hd B y hy J h_alg_map_mem_2 left_kernel_of_one_minus_eps ξ hξ h_weight_bound_5 h_dim_eq_rank
  obtain ⟨aeval_scaling_homogeneous_norm_and_integral_dependence, -, -, -, hint, -, h_reg, -⟩ := main_result_height_axioms_conjunction
  have hcoe : ∀ j, ((eval_weighted_map y j : 𝓞 F) : F) = eval_weighted_map (fun b i => ((y b i : 𝓞 F) : F)) j := lagrange_interp_commutes_coe y
  obtain ⟨μ, hμ, h_basic_bounds⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ h_weight_bound_5
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = eval_weighted_map (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at h_basic_bounds
  have h_eval_gen_eq : ∀ j, ((eval_weighted_map y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have h_monomial_def : X = μ • ξ := funext fun j => by simp [h_basic_bounds j]
  have nonzero_on_ball : X ≠ 0 := by rw [h_monomial_def]; exact smul_ne_zero hμ hξ
  have h_g_le_x : degree_weight_finsupp X = degree_weight_finsupp ξ := by rw [h_monomial_def]; exact aeval_scaling_homogeneous_norm_and_integral_dependence F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, h_continuous_on_3⟩ := h_transpose_commute N F hN X nonzero_on_ball
  have h_val_bound_2 : eval_weighted_map y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (h_eval_gen_eq j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, pair_element, j_eq_j_prime, omega1_relation, h_extra_11, hr1, norm_inv_two_real_le_one, h_bezout, hcc, log_height_upper_bound_height_bounds_and_monotonicity, hg, hnorm⟩ :=
    hP d F hd (eval_weighted_map y j₁) (eval_weighted_map y j₂) h_val_bound_2
  have h_lift_preserves_pair : (![((eval_weighted_map y j₁ : 𝓞 F) : F), ((eval_weighted_map y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [h_eval_gen_eq, h_eval_gen_eq]
  obtain ⟨H, hH⟩ : ∃ H, H = degree_weight_finsupp (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [h_lift_preserves_pair, ← hH] at log_height_upper_bound_height_bounds_and_monotonicity hnorm
  rw [← hH] at h_continuous_on_3
  obtain ⟨S, hS⟩ : ∃ S, S = exponential_error_bound_height_and_lattice_definitions F d := ⟨_, rfl⟩
  rw [← hS] at log_height_upper_bound_height_bounds_and_monotonicity hnorm hg h_extra_11
  have moller_character_formula : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast moller_character_formula
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (h_reg F 0 0 (fun _ _ => 0) ∅).1
  have h_house_bound_3 : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (le_max_left _ _)
  have h_shifted_eval : 1 ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold exponential_error_bound_height_and_lattice_definitions; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_s_le_bound : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    rw [hS]; unfold exponential_error_bound_height_and_lattice_definitions error_bound_coefficient discriminant_log_bound_height_and_lattice_definitions_3; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (max_house_of_matrix_entries B) by linarith) h0
    linarith
  have hc : ((factorial_bound_N_q_d_t_u N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold factorial_bound_N_q_d_t_u; push_cast; ring
  rw [hc] at left_kernel_of_one_minus_eps
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at left_kernel_of_one_minus_eps
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have d_plus_one_sq : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) d_plus_one_sq
  have h_pos_2 : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) h_shifted_eval (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h_val_nonneg : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have modular_form_fourier_parity : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * discriminant_log_bound_height_and_lattice_definitions_3 B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤
        64 * P * discriminant_log_bound_height_and_lattice_definitions_3 B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have log_height_nonneg_2 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) h_pos_2.le
  obtain ⟨h_zero_smul, l_pos⟩ : ∃ h_zero_smul : ℝ, h_zero_smul = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have h_factorization_3 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have eval_at_zero : 0 ≤ h_zero_smul := by
    rw [l_pos]; exact add_nonneg (Real.log_nonneg h_factorization_3) (mul_nonneg (Nat.cast_nonneg _) log_height_nonneg_2)
  have h_y_witness : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := h_alg_map_mem_2 b i
    rw [← hY] at h1
    unfold height_bound_monomial_system.log_house at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have h_nonvanishing_result : ∀ j, house (X j) ≤ Real.exp h_zero_smul := fun j => by
    rw [hX]
    refine (lagrange_interp_house_bound _ _ h_y_witness j).trans (le_of_eq ?_)
    rw [l_pos, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, height_bound_monomial_system.log_house (eval_weighted_map y j) ≤ h_zero_smul := fun j => by
    unfold height_bound_monomial_system.log_house
    rw [h_eval_gen_eq]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp h_zero_smul)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (h_nonvanishing_result j))
      _ = h_zero_smul := by rw [max_eq_right (Real.one_le_exp eval_at_zero), Real.log_exp]
  have height_bound : H ≤ h_zero_smul := by
    rw [hH]
    refine hint F 2 _ h_zero_smul (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact h_eval_gen_eq j₁ ▸ RingOfIntegers.isIntegral_coe (eval_weighted_map y j₁)
      · show IsIntegral ℤ (X j₂)
        exact h_eval_gen_eq j₂ ▸ RingOfIntegers.isIntegral_coe (eval_weighted_map y j₂)
    · intro k
      fin_cases k
      · exact h_nonvanishing_result j₁
      · exact h_nonvanishing_result j₂
  have E2 : h_zero_smul + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_factorization_3)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) =
            (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 h_pos_2.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * discriminant_log_bound_height_and_lattice_definitions_3 B :=
          le_mul_of_one_le_right (by positivity) h_shifted_eval
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ 16 * P * discriminant_log_bound_height_and_lattice_definitions_3 B := by gcongr
      have reduction_coordinate_height_dichotomy : 0 ≤ (N.factorial : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B := by positivity
      have h7 : 0 ≤ P * discriminant_log_bound_height_and_lattice_definitions_3 B := mul_nonneg hP0 (by linarith)
      linarith
    rw [l_pos]
    linarith
  have h_integral_bound : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [h_g_le_x.symm] at h_dim_eq_rank
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le h_dim_eq_rank h_continuous_on_3
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have h_finite_size : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have h_bound_11 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ composite_bound_expression_witt_vector_filtration_2 N q d t := by
    have : N + 1 ≤ composite_bound_expression_witt_vector_filtration_2 N q d t := by unfold composite_bound_expression_witt_vector_filtration_2; omega
    exact_mod_cast this
  have h_height_nonneg_2 : H / J * J = H := div_mul_cancel₀ H h_pos_2.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], height_bound_monomial_system.log_house x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, h_height_nonneg_2]
    have h1 := log_height_upper_bound_height_bounds_and_monotonicity x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have snd_3 : ∀ x ∈ [a, cc, s₀, t₀], height_bound_monomial_system.log_house x ≤ (composite_bound_expression_witt_vector_filtration_2 N q d t : ℝ) * J := fun x hx => by
    have h1 := log_height_upper_bound_height_bounds_and_monotonicity x hx
    have h2 := mul_le_mul_of_nonneg_right hwb h_pos_2.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 omega1_relation) h_val_bound_2 hr1
  refine ⟨j₁, j₂, pair_element, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { nonsingular_implies_nonzero_entry := hj
      discriminant_valuation_bound_lex_gamma_valuation_homomorphism := j_eq_j_prime
      m_zero_neq := omega1_relation
      negation_le := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ 16 * P * discriminant_log_bound_height_and_lattice_definitions_3 B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B := by positivity
        have h3 : 0 ≤ P * discriminant_log_bound_height_and_lattice_definitions_3 B := mul_nonneg hP0 (by linarith)
        linarith
      bounded_homogeneous_vanishing := hr1
      cross_annihilation_identity := norm_inv_two_real_le_one
      ideal_contains_constant_nonzero := h_bezout
      g_nonzero := hg0
      cc_ne_zero := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div h_pos_2]
        exact h_integral_bound
      h_le := by rw [div_le_iff₀ h_pos_2]; linarith
      log_house_bound_8 := hsize a (by simp)
      log_house_bound_4 := hsize cc (by simp)
      log_house_bound_9 := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      log_house_bound_3 := snd_3 s₀ (by simp)
      log_house_le_bound := snd_3 t₀ (by simp)
      norm := by
        rw [mul_assoc, h_height_nonneg_2]
        have := mul_le_mul_of_nonneg_right moller_column_decomposition hS0
        linarith }

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
