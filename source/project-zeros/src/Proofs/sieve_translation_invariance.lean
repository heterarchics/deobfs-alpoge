module

public import Proofs.sieve_weight_construction
public import Proofs.equivariant_lifting_mod_pn
public import Proofs.shifted_weight_sieve
public import Proofs.galois_measure_approximation
public import Proofs.cone_module_reindexing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shifted_weight_sieve_decomposition

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem translation_invariance_of_distance {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := op_lipschitz (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := op_lipschitz ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := op_lipschitz (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := op_lipschitz u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

open Classical in
theorem sieve_decomposition_main {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') (h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hTS : (T : ℝ) = S)
    {Z : product_finite_type → (α : σ) → vec_mod_q w.D (q α)} {X' : product_finite_type → (α : σ) → vec_mod_q w.D (q' α)} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (hd : Disjoint I I') (h_subset_4 : uniform_random_variable (shifted_pair Z X')) (h_depends_on_7 : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I)) (h_gamma_bound : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) Z)
    (hXI : measurable_wrt X' (coordinate_projection_probabilistic_independence_bounds I')) (hIX : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I') X') {y₀ : w.W.M.F} {f₀ : Nat.Primes → ℝ}
    (h_last_component_28 : ∀ P ∈ ω.S, ∀ E : σ × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.valid_modular_assignment P n (delta_i S) E (scaled_pair_of_spectral_projections w fun α o => add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o α) (lift_vec_to_O (w.basis_poly_term 1) (X' o α))) →
        dist (w.residual_map P y₀) (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ f₀ P)
    (y : w.W.M.F) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.valid_modular_assignment P n (4 * delta_i S) E (scaled_pair_of_spectral_projections w fun γ o => matrix_split_data.sum_couple Z X' γ o) ∧
      (dist (w.residual_map P y) ((((w.residual_map P y₀ ⊞₂ θ • kernel_quotient_path_construction (w.A.res P) X') ⊞₂ T • kernel_quotient_path_construction (w.A.res P) Z) ⊞₂
          T • indexed_module_construction (w.A.res P) I) ⊞₂ θ • indexed_module_construction (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.residual_map P y) (w.omega_is_good.cone_module_from_family P n (shifted_weight_function_shifted_weight_sieve_decomposition a θ P) E) ≤ f₀ P + S⁻¹ ^ 2) := by
  classical
  have h_height_bound_6 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.tendsto_to_zero_transverse_tendsto ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_D_le_S
  have triple_sum_card_le : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card (σ × (L ≃ₐ[ℚ] L))) : (0 : ℝ) ≤ _); linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    linarith
  have h_measure_bound_3 : 0 ≤ additive_combinatorics_sieve.delta_i S := by unfold additive_combinatorics_sieve.delta_i; positivity
  have galois_action_bound : additive_combinatorics_sieve.delta_i S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold additive_combinatorics_sieve.delta_i
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have h_galois_action_bound : S * additive_combinatorics_sieve.delta_i S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * additive_combinatorics_sieve.delta_i S = S⁻¹ ^ 19 := by unfold additive_combinatorics_sieve.delta_i; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have h_hom_le_mul : additive_combinatorics_sieve.delta_i S ≤ S * additive_combinatorics_sieve.delta_i S := le_mul_of_one_le_left h_measure_bound_3 (by linarith)
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have log_height_division_bound : ∀ x y : ℝ, 0 ≤ x → x * S ^ 20 ≤ y → x / y ≤ additive_combinatorics_sieve.delta_i S := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_div]; exact h_measure_bound_3
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_iff₀ hy]
    unfold additive_combinatorics_sieve.delta_i
    rw [inv_pow]
    calc x = (S ^ 20)⁻¹ * (x * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
  have h_card_bound_8 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  have h_mem_z : uniform_random_variable Z := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_4).1
  have h_det_unit : uniform_random_variable X' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_4).2.1
  have approximation_bound_4 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) s_pow_20_pos).trans (h_eq_q α)
  have h_card_lower_bound : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact h_det_norm_lower_bound α P hP
  have h_card_bound_62 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ additive_combinatorics_sieve.delta_i S := fun α =>
    log_height_division_bound _ _ (by positivity) (h_card_lower_bound α)
  have h_card_bound_33 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ additive_combinatorics_sieve.delta_i S := fun α =>
    log_height_division_bound _ _ (by positivity) ((h_card_lower_bound α).trans (approximation_bound_4 α))
  have h_discrepancy_bound : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * additive_combinatorics_sieve.delta_i S := fun α => by
    rw [mul_div_assoc]
    exact mul_le_mul hD (log_height_division_bound _ _ (Nat.cast_nonneg _) (h_eq_q α)) (by positivity) hS0.le
  have h_lower_bound_3 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
    rw [Nat.cast_pow]; exact (hq α).2 P hP
  have h_lower_bound_q : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact (hq' α).2 P hP
  obtain ⟨Θ, tiling_type, _, _, _, _, _, _, dec, eigenvalue_2_decomposition_partial, F, F', Q, Q', hinj, coeff_zero_injective, h_frobenius_defect_eq, residue_map_decomp, hU, h_witness_36, h_homogeneous_mul⟩ :=
    lifting_with_error_bound h_subset_4 (m := (P : ℕ) ^ n) (fun α => additive_combinatorics_sieve.matrix_split_data.nat_le_from_scaled_bound h_height_bound_6 (h_lower_bound_3 α))
      (fun α => additive_combinatorics_sieve.matrix_split_data.nat_le_from_scaled_bound h_height_bound_6 (h_lower_bound_q α))
  have h_e_eq_zero := galois_measure_approximation.combined_galois_measure_bound w hSp h_frobenius_defect_eq residue_map_decomp hU (t := 4 * additive_combinatorics_sieve.delta_i S)
    (fun α => (h_witness_36 α).trans ((h_card_bound_33 α).trans (by linarith)))
    (fun α => (h_homogeneous_mul α).trans ((h_card_bound_62 α).trans (by linarith)))
  refine ⟨_, h_e_eq_zero, fun cone_satisfaction => ?_⟩
  obtain ⟨hA, -, nonvanishing_log_representation⟩ := id ha
  have h_apply_2 : ∀ i, decreasing_truncated_sequence_prop n (a P i) := (hA P hP).1
  have boundary_ne_top : ∀ i j μ, (a P i j μ : ℝ) ≤ S := (hA P hP).2
  have log_height_bound_9 : (n : ℝ) * Real.log P ≤ S := nonvanishing_log_representation P hP
  have h_pow_bound_8 : ∀ α, ∀ P' ∈ ω.S, (P' : ℕ) ^ n ≤ q α := fun α P' hP' =>
    additive_combinatorics_sieve.matrix_split_data.nat_le_from_scaled_bound h_height_bound_6 (by rw [Nat.cast_pow]; exact (hq α).2 P' hP')
  have h_card_pow_bound_2 : ∀ α, ∀ P' ∈ ω.S, (Fintype.card w.D : ℝ) * (P' : ℝ) ^ n * S ^ 20 ≤ q α := fun α P' hP' =>
    (h_det_norm_lower_bound α P' hP').trans (approximation_bound_4 α)
  obtain ⟨-, -, htP⟩ := main_construction_property_shifted_weight_sieve_decomposition (by linarith) hω ha h_pow_bound_8 h_card_pow_bound_2
    (X := fun α o => add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o α) (additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α))) (matrix_split_data.basis_transfer_preserves_independence (w.basis_poly_term 1) h_subset_4)
  obtain ⟨-, -, -, E'', h_inclusion_matrix⟩ := htP P hP
  obtain ⟨transcendence_basis_implies_intermediate_field_generation, derivation_vanishing_2⟩ := galois_measure_approximation.combined_approximation_error_bound w hSp h_frobenius_defect_eq residue_map_decomp h_subset_4 hU h_witness_36 h_homogeneous_mul
  have log_witness_bound : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
  have h_comp_cond : ∀ t h : ℝ, 0 ≤ sqrt_three_tau_power_plus_tau_h t h := fun t h => Real.sqrt_nonneg _
  have h1 : dist (w.residual_map P y₀) (w.omega_is_good.cone_module_from_family P n (a P) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2)) ≤
      f₀ P + S⁻¹ ^ 4 := by
    have h_in_image : ∀ i : σ × (L ≃ₐ[ℚ] L), probability_x (fun o => E'' i o ≠ basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2) ≤
        additive_combinatorics_sieve.delta_i S + (additive_combinatorics_sieve.delta_i S + additive_combinatorics_sieve.delta_i S + S * additive_combinatorics_sieve.delta_i S) := fun i =>
      (additive_combinatorics_sieve.matrix_split_data.triangle_inequality_discrepancy (E'' i)
        (fun o => w.sieve_map_definition P n (i.2 • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1)
          (add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o i.1) (additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o i.1)))))
        (fun o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2)).trans
          (add_le_add (h_inclusion_matrix.2 i) ((derivation_vanishing_2 i.1 i.2).trans (by linarith [h_card_bound_33 i.1, h_card_bound_62 i.1, h_discrepancy_bound i.1])))
    have h_integrable_15 := w.omega_is_good.distance_bound_via_agreement P h_apply_2 boundary_ne_top h_inclusion_matrix.1 transcendence_basis_implies_intermediate_field_generation (by positivity) (by linarith) h_in_image
    have weight_lower_bound : dist (w.omega_is_good.cone_module_from_family P n (a P) E'')
        (w.omega_is_good.cone_module_from_family P n (a P) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2)) ≤ S⁻¹ ^ 4 := by
      refine h_integrable_15.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left triple_sum_card_le (by linarith))
        (h_comp_cond _ _)).trans ?_)
      exact cubic_bound_inverse_fourth.cubic_bound_inverse_fourth_2 h_height_bound_6 (by positivity) (by linarith) log_witness_bound log_height_bound_9
    calc dist (w.residual_map P y₀) (w.omega_is_good.cone_module_from_family P n (a P) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2))
        ≤ dist (w.residual_map P y₀) (w.omega_is_good.cone_module_from_family P n (a P) E'') + dist (w.omega_is_good.cone_module_from_family P n (a P) E'')
            (w.omega_is_good.cone_module_from_family P n (a P) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2)) :=
          dist_triangle _ _ _
      _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_last_component_28 P hP E'' h_inclusion_matrix) weight_lower_bound
  have h_inv_submult : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hct : (Fintype.card σ : ℝ) * additive_combinatorics_sieve.delta_i S ≤ S⁻¹ ^ 19 := by
    calc (Fintype.card σ : ℝ) * additive_combinatorics_sieve.delta_i S ≤ S * additive_combinatorics_sieve.delta_i S := mul_le_mul_of_nonneg_right hcard h_measure_bound_3
      _ = S⁻¹ ^ 19 := by unfold additive_combinatorics_sieve.delta_i; field_simp
  have h_forall_f : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_card_bound_33 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_sum_bound_8 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_card_bound_62 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_intro_var_19 := matrix_split_data.entropy_and_log_card_bound h_mem_z hS0.le (fun α => (hq α).1) hcard
  have h_continuous_on_3 := matrix_split_data.entropy_and_log_card_bound h_det_unit hS0.le (fun α => (hq' α).1) hcard
  have log_smooth : 0 ≤ Real.log (Fintype.card ((α : σ) → vec_mod_q w.D (q α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have card_log_nonneg_2 : 0 ≤ Real.log (Fintype.card ((α : σ) → vec_mod_q w.D (q' α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have r_injective := (w.bijectivity_of_composed_map hSp n).1
  have hη := (galois_measure_approximation.decomposition_distance_bound_via_entropy (w.core P).W' (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) r_injective
    h_mem_z hinj (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).1 h_witness_36 (h_forall_f.trans h_inv_submult)).trans
      (additive_combinatorics_sieve.matrix_split_data.upper_bound_zmod_density_equidistribution h_height_bound_6 (Finset.sum_nonneg fun α _ => by positivity) h_forall_f log_smooth h_intro_var_19.2)
  have eta_bound := (galois_measure_approximation.decomposition_distance_bound_via_entropy (w.core P).W' (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) r_injective
    h_det_unit coeff_zero_injective (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).2.1 h_homogeneous_mul (h_sum_bound_8.trans h_inv_submult)).trans
      (additive_combinatorics_sieve.matrix_split_data.upper_bound_zmod_density_equidistribution h_height_bound_6 (Finset.sum_nonneg fun α _ => by positivity) h_sum_bound_8 card_log_nonneg_2 h_continuous_on_3.2)
  have proper_analytic_data_22 : uniform_random_variable (shifted_pair (shifted_pair (fun o (i : σ × (L ≃ₐ[ℚ] L)) => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2) Q)
      (shifted_pair (fun o (i : σ × (L ≃ₐ[ℚ] L)) => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2) Q')) := by
    let inverse_complexity_factor : vec_mod_q w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.bijectivity_of_composed_map hSp n)
    let Φ : (σ → vec_mod_q w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) inverse_complexity_factor).trans (Equiv.curry _ _ _).symm
    convert independent_family_measure.indep_equiv_map hU
      ((Φ.prodCongr (Equiv.refl _)).prodCongr (Φ.prodCongr (Equiv.refl _))) using 1 <;> (funext o; rfl)
  have h_t_upper_bound : ∀ i j μ, a P i j μ ≤ T := fun i j μ => by
    rw [← NNReal.coe_le_coe, hTS]; exact boundary_ne_top i j μ
  have h3 := w.omega_is_good.additive_energy_decoupling_bound P h_card_bound_8 (θ := θ) h_apply_2 (fun i μ => h_t_upper_bound i 0 μ) h_t_upper_bound hd h_mem_z.1 h_det_unit.1 h_depends_on_7 h_gamma_bound
    hXI hIX proper_analytic_data_22 hη eta_bound
    (f := fun i z => w.sieve_map_definition P n (i.2 • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (z i.1)))
    (f' := fun i z => w.sieve_map_definition P n (i.2 • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (z i.1))) (τ' := additive_combinatorics_sieve.delta_i S) h_measure_bound_3 (by linarith)
    (fun i => (galois_measure_approximation.measure_bound_galois_nonvanishing w hSp h_frobenius_defect_eq (Q := Q) i.1 i.2).trans ((h_witness_36 i.1).trans (h_card_bound_33 i.1)))
    (fun i => (galois_measure_approximation.measure_bound_galois_nonvanishing w hSp residue_map_decomp (Q := Q') i.1 i.2).trans ((h_homogeneous_mul i.1).trans (h_card_bound_62 i.1)))
  have h4 : 4 * S * Fintype.card (σ × (L ≃ₐ[ℚ] L)) * sqrt_three_tau_power_plus_tau_h (2 * additive_combinatorics_sieve.delta_i S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left triple_sum_card_le (by linarith)) (h_comp_cond _ _)).trans ?_
    exact cubic_quartic_inequality h_height_bound_6 (by positivity) (by linarith) log_witness_bound log_height_bound_9
  have hsplit : w.omega_is_good.cone_module_from_family P n (shifted_weight_function_shifted_weight_sieve_decomposition a θ P) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2) =
      w.omega_is_good.cone_module_from_family P n (fun i j μ => min (a P i j μ) θ) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2) ⊞₂
        w.omega_is_good.cone_module_from_family P n (fun i j μ => a P i j μ - θ) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2) := by
    have h_iterate_stabilized := ((shifted_weight_preserves_condition ha hσ θ).1 P hP).1
    rw [← additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_invariant_under_reindexing w.omega_is_good P n (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)).symm h_iterate_stabilized h_e_eq_zero.1]
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.sum_type_decomposition w.omega_is_good P h_card_bound_8 (fun k => h_iterate_stabilized _) ?_]
    · rfl
    · convert independent_family_measure.indep_equiv_map h_e_eq_zero.1
        (Equiv.arrowCongr (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)) (Equiv.refl (ZMod ((P : ℕ) ^ n)))) using 1 <;>
        (funext o; rfl)
  rw [hsplit]
  have h2 := translation_invariance_of_distance (w.residual_map P y₀)
    (w.omega_is_good.cone_module_from_family P n (a P) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2))
    (θ • kernel_quotient_path_construction (w.A.res P) X') (T • kernel_quotient_path_construction (w.A.res P) Z) (T • indexed_module_construction (w.A.res P) I) (θ • indexed_module_construction (w.A.res P) I')
  have hfin := additive_combinatorics_sieve.matrix_split_data.bound_N_times_T_inv (f := f₀ P) h_height_bound_6 θ.2 hθ
  have derivation_comb_zero := dist_triangle4 (w.residual_map P y)
    ((((w.residual_map P y₀ ⊞₂ θ • kernel_quotient_path_construction (w.A.res P) X') ⊞₂ T • kernel_quotient_path_construction (w.A.res P) Z) ⊞₂ T • indexed_module_construction (w.A.res P) I) ⊞₂
      θ • indexed_module_construction (w.A.res P) I')
    ((((w.omega_is_good.cone_module_from_family P n (a P) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2 + basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2) ⊞₂
      θ • kernel_quotient_path_construction (w.A.res P) X') ⊞₂ T • kernel_quotient_path_construction (w.A.res P) Z) ⊞₂ T • indexed_module_construction (w.A.res P) I) ⊞₂ θ • indexed_module_construction (w.A.res P) I')
    (w.omega_is_good.cone_module_from_family P n (fun i j μ => min (a P i j μ) θ) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F o i.1) i.2) ⊞₂
      w.omega_is_good.cone_module_from_family P n (fun i j μ => a P i j μ - θ) (fun i o => basis_evaluation_map (w.basis_poly_term 1) (galois_measure_approximation.density_x w P hSp n) (F' o i.1) i.2))
  rw [hTS] at h3
  have h5 := derivation_comb_zero.trans (add_le_add (add_le_add cone_satisfaction h2) h3)
  have reduction_coordinate_height_dichotomy := h5.trans (add_le_add (add_le_add le_rfl h1)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  exact reduction_coordinate_height_dichotomy.trans hfin

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shifted_weight_sieve_decomposition
