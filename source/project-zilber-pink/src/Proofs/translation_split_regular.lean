module
public import Proofs.field_sieve_approximation_2
public import Proofs.bounded_coefficient_cond
public import Proofs.ne_zero_sum_elim
public import Proofs.field_ext_decoding_bound
public import Proofs.large_sieve_local
public import Proofs.entropy_distance_bounds
public import Proofs.field_galois_approximation_transfer
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
public import Proofs.density_equidistribution_bounds
public import Proofs.decoding_density_bounds
public import Proofs.additive_energy_bound
public import Proofs.field_galois_approximation_2
public import Proofs.reduction_mod_prime_power
public import Proofs.projection_module_properties
public import Proofs.cubic_inverse_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem translation_distance_nonexpansion {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := shift_preserves_distance_orthogonal_shift_algebra (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := shift_preserves_distance_orthogonal_shift_algebra ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := shift_preserves_distance_orthogonal_shift_algebra (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := shift_preserves_distance_orthogonal_shift_algebra u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.split {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q')
    (h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    {β : L ≃ₐ[ℚ] L} (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ)) β
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have h_height_bound_10 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.monotone_predicate_le ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.nat_exp_growth_bound
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have h_measure_bound_3 : 0 ≤ delta_i S := by unfold delta_i; positivity
  have galois_action_bound : delta_i S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold delta_i
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have h_galois_action_bound : S * delta_i S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * delta_i S = S⁻¹ ^ 19 := by unfold delta_i; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have h_hom_le_mul : delta_i S ≤ S * delta_i S := le_mul_of_one_le_left h_measure_bound_3 (by linarith)
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_subset_5, h_depends_on_7, h_gamma_bound, hXI, hIX⟩ := matrix_split_data.existence_independent_local_processes (D := w.D) q q'
  have h_mem_z_2 : proper_analytic_action_data Z := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_5).1
  have h_det_unit : proper_analytic_action_data X' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_5).2.1
  have hst' := additive_combinatorics_sieve.matrix_split_data.preserved_under_truncation ha hσ θ
  have param_size_bound : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q q') := fun x => by
    cases x with
    | inl α => exact hq α
    | inr α => exact hq' α
  refine main_construction_data_additive_combinatorics_sieve.from_field_galois_approximation hst' hω (X := fun γ o => matrix_split_data.sum_couple Z X' γ o) (matrix_split_data.sum_couple_preserves_independence h_subset_5) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_sum_eq_n, h_last_component_19⟩ :=
    h (fun α o => add_basis_repr_to_zmod (w.ext_galois_basis β) (Z o α) (inv_apply_2 (w.ext_galois_basis β) (X' o α))) (matrix_split_data.basis_transfer_preserves_independence (w.ext_galois_basis β) h_subset_5)
  have h_intro_var_36 := matrix_split_data.entropy_and_log_card_bound h_mem_z_2 hS0.le (fun α => (hq α).1) hcard
  have h_continuous_on_4 := matrix_split_data.entropy_and_log_card_bound h_det_unit hS0.le (fun α => (hq' α).1) hcard
  have h_prod_not_in_d : H (coordinate_projection_probabilistic_independence_bounds I) ≤ S ^ 2 := (entropy_deterministic_map h_mem_z_2.1 h_gamma_bound).trans h_intro_var_36.1
  have entropy_bound_sq : H (coordinate_projection_probabilistic_independence_bounds I') ≤ S ^ 2 := (entropy_deterministic_map h_det_unit.1 hIX).trans h_continuous_on_4.1
  obtain ⟨y, hy, h_ae_nonsingular⟩ := w.rat_construction_with_local_data hreg hy₀ hB h_mem_z_2.1 h_det_unit.1 h_intro_var_36.1 h_continuous_on_4.1 h_prod_not_in_d entropy_bound_sq hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → saturation_set → ZMod ((P : ℕ) ^ n),
      w.valid_modular_assignment P n (4 * delta_i S) E (fun γ => w.twisted_module_map β (matrix_split_data.sum_couple Z X' γ)) ∧
      (dist (w.truncated_composition_in_kernel P y) ((((w.truncated_composition_in_kernel P y₀ ⊞₂ θ • gamma_condition (w.A.res P) X') ⊞₂ T • gamma_condition (w.A.res P) Z) ⊞₂
          T • indexed_module_construction (w.A.res P) I) ⊞₂ θ • indexed_module_construction (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h_card_bound_6 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    have hrd : ∀ x : 𝓞 L, w.gamma_existence_2 P n x = w.ring_hom_map P hSp n x := fun x => w.reduction_congruence_equiv hSp n x
    have hρ : ∃ j, IsUnit (w.ring_hom_map P hSp n (w.ext_galois_basis β j)) := by
      obtain ⟨j, hj⟩ := w.basis_unit_mod_prime_power hSp β n
      exact ⟨j, by rwa [hrd] at hj⟩
    have h_lower_bound : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have h_lower_bound_q : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have h_log_cubed_eq_3 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ delta_i S / 4 := fun α =>
      additive_combinatorics_sieve.matrix_split_data.ratio_bound_by_density_function hS0 (Nat.cast_nonneg _) (h_lower_bound α)
    have h_bound_ineq : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ delta_i S / 4 := fun α =>
      additive_combinatorics_sieve.matrix_split_data.ratio_bound_by_density_function hS0 (Nat.cast_nonneg _) (h_lower_bound_q α)
    have h_q_3 : ∀ α, (q' α : ℝ) / q α ≤ delta_i S := fun α =>
      additive_combinatorics_sieve.matrix_split_data.ratio_bound_zmod_density_equidistribution hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (h_eq_q α)
    have h_discrepancy_bound : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * delta_i S := fun α => by
      rw [mul_div_assoc]
      exact mul_le_mul hD (h_q_3 α) (by positivity) hS0.le
    obtain ⟨Θ, tiling_type, _, _, _, _, _, _, dec, eigenvalue_2_decomposition_partial, F, F', Q, Q', hinj, coeff_zero_injective, h_frobenius_defect_eq, residue_map_decomp, hU, h_witness_49, h_homogeneous_mul⟩ :=
      matrix_split_data.existence_of_decoding_maps_with_error_bounds (w.ext_galois_basis β) (w.ring_hom_map P hSp n) hρ h_subset_5
        (fun α => additive_combinatorics_sieve.matrix_split_data.nat_le_from_scaled_bound h_height_bound_10 (h_lower_bound α)) (fun α => additive_combinatorics_sieve.matrix_split_data.nat_le_from_scaled_bound h_height_bound_10 (h_lower_bound_q α))
    have h_e_eq_zero := matrix_split_data.combined_decoder_house_bound (w.ext_galois_basis β) (w.ring_hom_map P hSp n) h_frobenius_defect_eq residue_map_decomp hU h_witness_49 h_homogeneous_mul (t := 4 * delta_i S)
      (fun α => (h_log_cubed_eq_3 α).trans (by linarith)) (fun α => (h_bound_ineq α).trans (by linarith))
    have h_split_degree_zero : w.valid_modular_assignment P n (4 * delta_i S) (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ)
        (fun γ => w.twisted_module_map β (matrix_split_data.sum_couple Z X' γ)) :=
      ⟨h_e_eq_zero.1, fun γ => by simpa only [hrd] using h_e_eq_zero.2 γ⟩
    refine ⟨_, h_split_degree_zero, fun cone_satisfaction => ?_⟩
    obtain ⟨-, -, htP⟩ := field_ext_transfer_bound w (β := β) (by linarith) hω ha hq
      (X := fun α o => add_basis_repr_to_zmod (w.ext_galois_basis β) (Z o α) (inv_apply_2 (w.ext_galois_basis β) (X' o α))) (matrix_split_data.basis_transfer_preserves_independence (w.ext_galois_basis β) h_subset_5)
    obtain ⟨h_apply_10, boundary_ne_top, log_height_bound_13, E'', h_inclusion_matrix⟩ := htP P hP
    obtain ⟨transcendence_basis_implies_intermediate_field_generation, derivation_vanishing_2⟩ := matrix_split_data.sum_decoder_error_bound (w.ext_galois_basis β) (w.ring_hom_map P hSp n) h_frobenius_defect_eq residue_map_decomp h_subset_5 hU h_witness_49 h_homogeneous_mul
    have almost_everywhere_diff : ∀ α, probability_x (fun o => F o α + F' o α ≠
        w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (add_basis_repr_to_zmod (w.ext_galois_basis β) (Z o α) (inv_apply_2 (w.ext_galois_basis β) (X' o α))))) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q α + (((P : ℕ) ^ n : ℕ) : ℝ) / q' α +
          (Fintype.card w.D : ℝ) * q' α / q α := fun α => by
      simpa only [hrd] using derivation_vanishing_2 α
    have log_witness_bound : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have h_comp_cond : ∀ t h : ℝ, 0 ≤ sqrt_three_tau_power_plus_tau_h t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.truncated_composition_in_kernel P y₀) (w.omega_is_good.cone_module_from_family P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have h_in_image : ∀ α, probability_x (fun o => E'' α o ≠ F o α + F' o α) ≤
          delta_i S + (delta_i S / 4 + delta_i S / 4 + S * delta_i S) :=
        fun α => (additive_combinatorics_sieve.matrix_split_data.triangle_inequality_discrepancy (E'' α)
          (fun o => w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (add_basis_repr_to_zmod (w.ext_galois_basis β) (Z o α) (inv_apply_2 (w.ext_galois_basis β) (X' o α)))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (h_inclusion_matrix.2 α) ((almost_everywhere_diff α).trans (by linarith [h_log_cubed_eq_3 α, h_bound_ineq α, h_discrepancy_bound α])))
      have h_integrable_10 := w.omega_is_good.distance_bound_via_agreement P h_apply_10 boundary_ne_top h_inclusion_matrix.1 transcendence_basis_implies_intermediate_field_generation (by positivity)
        (by linarith) h_in_image
      have weight_lower_bound : dist (w.omega_is_good.cone_module_from_family P n (a P) E'') (w.omega_is_good.cone_module_from_family P n (a P) (fun α o => F o α + F' o α)) ≤
          S⁻¹ ^ 4 := by
        refine h_integrable_10.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (h_comp_cond _ _)).trans ?_)
        exact cubic_bound_inverse_fourth.cubic_bound_inverse_fourth_2 h_height_bound_10 (by positivity) (by linarith) log_witness_bound log_height_bound_13
      calc dist (w.truncated_composition_in_kernel P y₀) (w.omega_is_good.cone_module_from_family P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.truncated_composition_in_kernel P y₀) (w.omega_is_good.cone_module_from_family P n (a P) E'') +
              dist (w.omega_is_good.cone_module_from_family P n (a P) E'') (w.omega_is_good.cone_module_from_family P n (a P) (fun α o => F o α + F' o α)) :=
            dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_last_component_19 P hP E'' h_inclusion_matrix) weight_lower_bound
    have affine_theta_formula : proper_analytic_action_data (pair_height_add F Q) := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).1
    have h_proper_action_4 : proper_analytic_action_data (pair_height_add F' Q') := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).2.1
    have h_forall_f_2 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_log_cubed_eq_3 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact additive_combinatorics_sieve.matrix_split_data.c_times_le_inv_pow_19 h_height_bound_10 (Nat.cast_nonneg _) hcard)
    have h_sum_bound_7 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_bound_ineq α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact additive_combinatorics_sieve.matrix_split_data.c_times_le_inv_pow_19 h_height_bound_10 (Nat.cast_nonneg _) hcard)
    have h_inv_submult : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have log_smooth : 0 ≤ Real.log (Fintype.card ((α : σ) → uniform_ball w.D (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have card_log_nonneg : 0 ≤ Real.log (Fintype.card ((α : σ) → uniform_ball w.D (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (gamma_condition (w.core P).W' Z) (gamma_condition (w.core P).W' (pair_height_add F Q)) ≤ S⁻¹ ^ 6 :=
      (matrix_split_data.distance_bound_via_decoding _ h_mem_z_2 hinj affine_theta_formula h_witness_49 (h_forall_f_2.trans h_inv_submult)).trans
        (additive_combinatorics_sieve.matrix_split_data.upper_bound_zmod_density_equidistribution h_height_bound_10 (Finset.sum_nonneg fun α _ => by positivity) h_forall_f_2 log_smooth h_intro_var_36.2)
    have eta_bound : dist (gamma_condition (w.core P).W' X') (gamma_condition (w.core P).W' (pair_height_add F' Q')) ≤ S⁻¹ ^ 6 :=
      (matrix_split_data.distance_bound_via_decoding _ h_det_unit coeff_zero_injective h_proper_action_4 h_homogeneous_mul (h_sum_bound_7.trans h_inv_submult)).trans
        (additive_combinatorics_sieve.matrix_split_data.upper_bound_zmod_density_equidistribution h_height_bound_10 (Finset.sum_nonneg fun α _ => by positivity) h_sum_bound_7 card_log_nonneg h_continuous_on_4.2)
    have h_t_upper_bound : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact boundary_ne_top α i μ
    have h3 := w.omega_is_good.additive_energy_decoupling_bound P h_card_bound_6 (θ := θ) h_apply_10 (fun α μ => h_t_upper_bound α 0 μ) h_t_upper_bound hd h_mem_z_2.1 h_det_unit.1 h_depends_on_7 h_gamma_bound hXI hIX
      hU hη eta_bound
      (f := fun α z => w.ring_hom_map P hSp n (inv_apply_2 (w.ext_galois_basis β) (z α)))
      (f' := fun α z => w.ring_hom_map P hSp n (inv_apply_2 (w.ext_galois_basis β) (z α))) (τ' := delta_i S / 4) (by positivity)
      (by linarith)
      (fun α => (matrix_split_data.single_decoder_error_transfer_q (w.ext_galois_basis β) (w.ring_hom_map P hSp n) h_frobenius_defect_eq h_witness_49 α).trans (h_log_cubed_eq_3 α))
      (fun α => (matrix_split_data.single_decoder_error_transfer_q (w.ext_galois_basis β) (w.ring_hom_map P hSp n) residue_map_decomp h_homogeneous_mul α).trans (h_bound_ineq α))
    have h4 : 4 * S * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * (delta_i S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (h_comp_cond _ _)).trans ?_
      exact cubic_quartic_inequality h_height_bound_10 (by positivity) (by linarith) log_witness_bound log_height_bound_13
    have hsplit : w.omega_is_good.cone_module_from_family P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ) =
        w.omega_is_good.cone_module_from_family P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.omega_is_good.cone_module_from_family P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.sum_type_decomposition w.omega_is_good P h_card_bound_6 (hst'.1 P hP).1 h_e_eq_zero.1
    rw [hsplit]
    have h2 := translation_distance_nonexpansion (w.truncated_composition_in_kernel P y₀) (w.omega_is_good.cone_module_from_family P n (a P) (fun α o => F o α + F' o α))
      (θ • gamma_condition (w.A.res P) X') (T • gamma_condition (w.A.res P) Z) (T • indexed_module_construction (w.A.res P) I) (θ • indexed_module_construction (w.A.res P) I')
    have hfin := additive_combinatorics_sieve.matrix_split_data.bound_N_times_T_inv (f := f₀ P) h_height_bound_10 θ.2 hθ
    have derivation_comb_zero := dist_triangle4 (w.truncated_composition_in_kernel P y)
      ((((w.truncated_composition_in_kernel P y₀ ⊞₂ θ • gamma_condition (w.A.res P) X') ⊞₂ T • gamma_condition (w.A.res P) Z) ⊞₂ T • indexed_module_construction (w.A.res P) I) ⊞₂
        θ • indexed_module_construction (w.A.res P) I')
      ((((w.omega_is_good.cone_module_from_family P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • gamma_condition (w.A.res P) X') ⊞₂
        T • gamma_condition (w.A.res P) Z) ⊞₂ T • indexed_module_construction (w.A.res P) I) ⊞₂ θ • indexed_module_construction (w.A.res P) I')
      (w.omega_is_good.cone_module_from_family P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.omega_is_good.cone_module_from_family P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := derivation_comb_zero.trans (add_le_add (add_le_add cone_satisfaction h2) h3)
    have reduction_coordinate_height_dichotomy := h5.trans (add_le_add (add_le_add le_rfl h1)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact reduction_coordinate_height_dichotomy.trans hfin
  choose! E hE nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation using key
  refine w.main_counting_simplified hreg (field_ext_transfer_bound w (by linarith) hω hst' param_size_bound (matrix_split_data.sum_couple_preserves_independence h_subset_5)) hy le_rfl E hE
    hf₀ (by linarith) h_sum_eq_n ?_
  exact prime_weight_structure.weight_exception_sum_bound.mono ω h_ae_nonsingular le_rfl fun P hP hg => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation P hP hg

end additive_combinatorics_sieve.Field.field_galois_approximation
