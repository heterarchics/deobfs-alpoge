module

public import Proofs.sieve_weight_construction
public import Proofs.galois_valuation_combining
public import Proofs.combined_jacobian_construction
public import Proofs.bilinear_form_independence_2
public import Proofs.covering_contraction
public import Proofs.projection_contraction_props
public import Proofs.pairwise_independence_sum
public import Proofs.cone_construction_properties
public import Proofs.sieve_complexity_bounds_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.rational_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace cone_module_product_expansion

theorem pythagorean_product_distance (v : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ τ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (a : σ × τ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    (E : σ × τ → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o i => E i o) :
    v.cone_module_from_family P n a E =
      span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun β => v.parallel_set P n (a (α, β)) (E (α, β)) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  have fiberwise_indep := fiberwise_independent hE
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (independent_implies hE) (x := fun i => mollifier_function_construction (v.sys P h7) n (a i) (E i))
    fun i => ⟨(additive_combinatorics_sieve.Cone.cone_construction_is_cone (v.sys P h7) (ha i)).apply_satisfies _ (fiberwise_indep i),
      (additive_combinatorics_sieve.Cone.cone_construction_is_cone (v.sys P h7) (ha i)).eqv.span_implies (fiberwise_indep i)⟩
  have hc : ∀ (b : ℕ → ℝ → ℝ≥0) (F : product_finite_type → ZMod ((P : ℕ) ^ n)),
      v.parallel_set P n b F = (v.core P).core_morphism_map (mollifier_function_construction (v.sys P h7) n b F) := fun b F => by
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
  have e1 := additive_combinatorics_sieve.Core.core_linear_map (v.core P) Finset.univ (fun i => mollifier_function_construction (v.sys P h7) n (a i) (E i))
  have eval_rename_sum_inr_eq_aeval_map := additive_combinatorics_sieve.Core.core_linear_map (v.core P) Finset.univ
    (fun α => span_of_finset_pairwise Finset.univ fun β => mollifier_function_construction (v.sys P h7) n (a (α, β)) (E (α, β)))
  have e2 : ∀ α, (v.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun β => mollifier_function_construction (v.sys P h7) n (a (α, β)) (E (α, β))) =
      span_of_finset_pairwise Finset.univ fun β => v.parallel_set P n (a (α, β)) (E (α, β)) := fun α => by
    rw [additive_combinatorics_sieve.Core.core_linear_map]; simp only [hc]
  calc v.cone_module_from_family P n a E = (v.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun i => mollifier_function_construction (v.sys P h7) n (a i) (E i)) := by
        rw [e1]; simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family, hc]
    _ = (v.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun β =>
          mollifier_function_construction (v.sys P h7) n (a (α, β)) (E (α, β))) := by
        rw [convex_hull_like_set.finset_sum_fubini hK (w := fun i => mollifier_function_construction (v.sys P h7) n (a i) (E i)) hmem]
    _ = _ := by rw [eval_rename_sum_inr_eq_aeval_map]; simp only [e2]

end cone_module_product_expansion

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rational_point_approximation_existence {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {S G : ℝ} (hreg : w.ultrafilter_growth_data sc.ω S G) (hc : w.supported_by_K_only ≤ sc.T)
    (hST : S ≤ sc.T) (w_height_gap : sc.e ≤ S⁻¹ ^ 14) (h_tau_le_galois : sc.τ ≤ delta_i S) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.valuation_lifting sc (q α) (a α))
    (h_sigma_in_s : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (X : ∀ α, product_finite_type → vec_mod_q w.D (q α))
    (hX : uniform_random_variable (fun o α => X α o)) :
    ∃ x' : w.W.M.F, w.IsRat x' (sc.G ^ 2 * S ^ 20) (sc.G ^ 2 * S ^ 20) ∧ dist x' (w.product_over_indexed_galois_families J X) ≤ S⁻¹ ∧
      sc.ω.weight_exception_sum_bound S⁻¹ fun P => ∀ E : σ × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        w.evasion_condition_field_sieve_construction_2 P sc.n sc.τ E (fun α => w.twisted_module_map 1 (X α)) →
          dist (w.residual_map P (w.product_over_indexed_galois_families J X)) (w.omega_is_good.cone_module_from_family P sc.n (fun i => a i.1 i.2) E) ≤ S⁻¹ := by
  classical
  have hIn : w.tendsto_to_zero_transverse_tendsto sc.ω := hreg.2.1
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hG : 100 ≤ sc.G := hT.trans sc.t_upper_bound
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  obtain ⟨h_det_unit, -⟩ := (indep_pi_iff (E := X)).mp hX
  obtain ⟨N₁, card_aut_eq⟩ : ∃ k : ℕ, k = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  obtain ⟨N₂, h_n2_def⟩ : ∃ k : ℕ, k = max (Fintype.card σ) 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N₁ := by rw [card_aut_eq]; exact Fintype.card_pos
  have hN₂ : 1 ≤ N₂ := by rw [h_n2_def]; exact le_max_right _ _
  have h_scale_result : Fintype.card σ ≤ N₂ := by rw [h_n2_def]; exact le_max_left _ _
  have term_tbjopz : Fintype.card w.D = N₁ := by
    rw [card_aut_eq, w.card_D_eq_finrank, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have imag_lower_bound : w.supported_by_K_only ≤ S := (le_self_pow₀ (moller_column_decomposition.trans hdc) (by norm_num)).trans hreg.2.2
  have n_le_s : (N₁ : ℝ) ≤ S := by rw [← term_tbjopz]; linarith
  have hM : (N₁ : ℝ) * N₂ ≤ S := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · have : N₂ = 1 := by simp [h_n2_def, h0]
      rw [this, Nat.cast_one, mul_one]; exact n_le_s
    · have : N₂ = Fintype.card σ := by rw [h_n2_def]; exact max_eq_left h0
      rw [Fintype.card_prod, Nat.cast_mul] at h_sigma_in_s
      rw [this, card_aut_eq, mul_comm]; exact h_sigma_in_s
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he₀ : sc.e ≤ S⁻¹ ^ 4 := w_height_gap.trans (pow_le_pow_of_le_one (by positivity) hu1 (by norm_num))
  set S₁ : ℝ := (N₁ : ℝ) * (sc.G + 2) with hS₁
  set B₁ : ℝ := (N₁ : ℝ) * sc.G + w.supported_by_K_only * N₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) with hB₁
  set S₂ : ℝ := (N₂ : ℝ) * (2 * S₁ + 2) with hS₂
  set e₂ : ℝ := 20 * (N₁ : ℝ) * S⁻¹ ^ 4 with he₂
  set B₂ : ℝ := (N₂ : ℝ) * B₁ + w.supported_by_K_only * N₂ * S₂ * Real.log (2 * S₂ / e₂) with hB₂
  obtain ⟨h_lambda1, def_x, h_b1_nonneg_2, one_le_s1, h_height_degree_bounds, k_log_ineq, hR, hB⟩ := sieve_complexity_error_bounds.sieve_complexity_bounds (d := (Fintype.card w.D : ℝ))
    (Λ := sc.ω.Λ) (e := sc.e) hS hG (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) hM imag_lower_bound moller_column_decomposition hdc he0
    w_height_gap sc.scale_bound hS₁ hB₁ hS₂ he₂ hB₂
  have mixed_sub : ∀ α, w.approximation_sequence (w.product_over_galois_family (J α) (X α)) (2 * S₁) B₁ e₂ ∧
      sc.ω.weight_exception_sum_bound (S⁻¹ ^ 3) fun P => dist (w.residual_map P (w.product_over_galois_family (J α) (X α)))
        (span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P ((J α τ').Y (X α))) ≤ e₂ + S⁻¹ ^ 3 := by
    intro α
    obtain ⟨h1, h2⟩ := w.approximate_linear_combination_bound Finset.univ (N := N₁) (by rw [card_aut_eq]; exact Finset.card_univ.le) hN₁
      (fun τ' => (J α τ').Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := S⁻¹ ^ 4)
      (e₁ := S⁻¹ ^ 3) (S := S₁) (fun τ' _ => ((J α τ').apply_satisfies _ (h_det_unit α)).step_mean)
      (fun τ' _ => additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w ((J α τ').approx _ (h_det_unit α)) le_rfl le_rfl he₀)
      (fun _ _ => le_rfl) (by linarith) (by linarith) (by positivity)
      (pow_le_one₀ (by positivity) hu1) (by positivity) hS₁ h_lambda1
    simp only [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have center_eq_comap := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.conditional_expectation_measurable_field_galois_approximation w J X h_det_unit
  obtain ⟨hA, hC⟩ := w.approximate_linear_combination_bound Finset.univ (N := N₂) (Finset.card_univ.le.trans h_scale_result) hN₂
    (fun α => w.product_over_galois_family (J α) (X α)) (fun _ => 1) sc.ω hIn (R₀ := 2 * S₁) (B₀ := B₁) (e₀ := e₂)
    (e₁ := S⁻¹ ^ 3) (S := S₂) (fun α _ => (center_eq_comap.1 α).2.step_mean) (fun α _ => (mixed_sub α).1)
    (fun _ _ => le_rfl) one_le_s1 h_b1_nonneg_2 h_height_degree_bounds k_log_ineq (by positivity) hS₂ def_x
  simp only [one_smul] at hA hC
  obtain ⟨hdist, h_log_cubed_eq_2, h_j_bound_2⟩ := sieve_complexity_error_bounds.sieve_error_term_bounds (m := (Fintype.card σ : ℝ)) (e := sc.e) hS
    (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) (by positivity) (by exact_mod_cast h_scale_result) hM he0.le w_height_gap
  obtain ⟨y, hy, h_directed⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hA hR hB h_j_bound_2
  refine ⟨y, hy, h_directed, ?_⟩
  have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum sc.ω (Finset.univ : Finset (σ × (L ≃ₐ[ℚ] L))) (fun _ => sc.e) _
    (fun i _ => (J i.1 i.2).names (X i.1) (h_det_unit i.1))
  have h_degree := prime_weight_structure.weight_condition_finset_sum sc.ω (Finset.univ : Finset σ) (fun _ => S⁻¹ ^ 3) _
    (fun α _ => (mixed_sub α).2)
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_matrix_eq_2 h_degree) hC) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      ← card_aut_eq]
    linarith
  rintro P hP ⟨⟨h_find_spec, hPs⟩, hPc⟩ E hE
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have fourier_parity : uniform_random_variable (fun o i => E i o) := by convert hE.1
  have hIs : ∀ α τ', w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (E (α, τ')) (fun o => lift_vec_to_O (w.basis_poly_term τ') (X α o)) := by
    intro α τ'
    refine ⟨(indep_pi_iff.mp fourier_parity).1 (α, τ'), ?_⟩
    have h := hE.2 α τ'
    have h_sum_elim_eq : (fun o => E (α, τ') o ≠ w.sieve_map_definition P sc.n (lift_vec_to_O (w.basis_poly_term τ') (X α o))) =
        fun o => E (α, τ') o ≠ w.sieve_map_definition P sc.n (τ' • w.twisted_module_map 1 (X α) o) := by
      funext o; rw [← w.galois_action_equivariance τ' (X α) o]
    rw [h_sum_elim_eq]; exact h
  have homogeneous_lift_valuation_coefficient_matrix_encoding := cone_module_product_expansion.pythagorean_product_distance w.omega_is_good h7 sc.n (fun i => a i.1 i.2) (fun i => (J i.1 i.2).iterative_join) E fourier_parity
  have modular_difference_expression_derivative : dist (span_of_finset_pairwise Finset.univ fun α => w.residual_map P (w.product_over_galois_family (J α) (X α)))
      (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P ((J α τ').Y (X α))) ≤
      Fintype.card σ * (e₂ + S⁻¹ ^ 3) := by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ((Finset.sum_le_sum fun α _ => hPs α (Finset.mem_univ α)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have opaque_X_property_from_group_data : ∀ α, dist (span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P ((J α τ').Y (X α)))
      (span_of_finset_pairwise Finset.univ fun τ' => w.omega_is_good.parallel_set P sc.n (a α τ') (E (α, τ'))) ≤ N₁ * sc.e := fun α => by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ((Finset.sum_le_sum fun τ' _ =>
      h_find_spec (α, τ') (Finset.mem_univ _) (E (α, τ')) (hIs α τ')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_aut_eq]
  have h_poly_expr : dist (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P ((J α τ').Y (X α)))
      (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun τ' => w.omega_is_good.parallel_set P sc.n (a α τ') (E (α, τ'))) ≤
      Fintype.card σ * (N₁ * sc.e) := by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ((Finset.sum_le_sum fun α _ => opaque_X_property_from_group_data α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [homogeneous_lift_valuation_coefficient_matrix_encoding]
  calc dist (w.residual_map P (w.product_over_indexed_galois_families J X))
        (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun τ' => w.omega_is_good.parallel_set P sc.n (a α τ') (E (α, τ')))
      ≤ dist (w.residual_map P (w.product_over_indexed_galois_families J X)) (span_of_finset_pairwise Finset.univ fun α => w.residual_map P (w.product_over_galois_family (J α) (X α))) +
          dist (span_of_finset_pairwise Finset.univ fun α => w.residual_map P (w.product_over_galois_family (J α) (X α)))
            (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P ((J α τ').Y (X α))) +
          dist (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P ((J α τ').Y (X α)))
            (span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise Finset.univ fun τ' => w.omega_is_good.parallel_set P sc.n (a α τ') (E (α, τ'))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (20 * N₂ * e₂ + S⁻¹ ^ 3) + Fintype.card σ * (e₂ + S⁻¹ ^ 3) + Fintype.card σ * (N₁ * sc.e) :=
        add_le_add_three hPc modular_difference_expression_derivative h_poly_expr
    _ ≤ S⁻¹ := hdist

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.rational_approximation
