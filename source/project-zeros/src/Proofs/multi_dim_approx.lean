module

public import Proofs.modular_gauss_sum_operations
public import Proofs.bilinear_independence_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

theorem multi_dim_approximation_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (le_self_pow_one bounded_rat_expr : ι → ℕ) [∀ i, NeZero (le_self_pow_one i)] [∀ i, NeZero (bounded_rat_expr i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (le_self_pow_one i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) →
      (∀ i τ j μ, a i τ j μ ≤ s τ j μ) → (∀ i, bounded_rat_expr i * E.Υ ≤ le_self_pow_one i) →
      uniform_random_variable (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one (fun i => modular_subtraction (X i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE ι _ _ m a s le_self_pow_one bounded_rat_expr _ _ X D hι haf approximation_bound_transfer hle hq hXD => ?_⟩
  obtain ⟨hc, hZT, -⟩ := hE
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_ez_le_et : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hZT
  have card_bound_8 : 2 * (Fintype.card ι : ℝ) ≤ E.sc.T := by
    have h1 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ jac_det_field (by omega)) hZT
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos h_z_nonneg κ, E.lower_bound_z]
    linarith
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have to_witness : ∀ {b : bounded_measurable_function L} {q : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m b q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have h_norm_sq_bound_4 : ∀ i, probability_x (fun o => E.w.twisted_module_map 1 (modular_subtraction (X i) (D i)) o ≠
      E.w.twisted_module_map 1 (X i) o + (fun _ => (-1 : 𝓞 L)) i * E.w.twisted_module_map 1 (D i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hw := (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.fiberwise_degree_bound (X i) (D i) (pairwise_independence_component hXD i)
      (fun y => -lift_vec_to_O (E.w.basis_poly_term 1) y) (bounded_analytic_matrix_approximation := bounded_rat_expr i) (fun δ => dual_neg_bound E δ)).2
    rw [bilinear_form_identity_modular_reduction_counting_independence]
    refine le_trans (le_of_eq (independent_family_measure.probability_congr fun o => ?_)) (le_trans hw ?_)
    · beta_reduce
      rw [neg_one_mul]
    · have hqX : (0 : ℝ) < le_self_pow_one i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (le_self_pow_one i))
      have h_upsilon_nonneg : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
      have h_inv_ge_one : ((bounded_rat_expr i : ℕ) : ℝ) * (E.Υ : ℝ) ≤ le_self_pow_one i := by exact_mod_cast hq i
      have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
      have log_height_division_bound : (Fintype.card E.w.D :  ℝ) * ((bounded_rat_expr i : ℕ) : ℝ) / le_self_pow_one i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) := by
        rw [div_le_div_iff₀ hqX h_upsilon_nonneg]
        nlinarith [mul_le_mul_of_nonneg_left h_inv_ge_one moller_character_formula]
      exact le_trans log_height_division_bound (card_ratio_bound_modular_reduction_counting_independence       E hc1 h_ez_le_et)
  have h_approx_cond_14 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.multi_index_reconstruction_distance E.ℛ (q := le_self_pow_one) (q' := bounded_rat_expr) (q'' := le_self_pow_one) (a := a) (a' := fun _ => s)
    card_bound_8 hc1 (fun i => to_witness (haf i)) (fun i => to_witness (approximation_bound_transfer i)) hle (fun i => (haf i).2.2.2.2) (fun i => (approximation_bound_transfer i).2.2.2.2)
    (fun i => (haf i).2.2.2.2) (X := X) (Y := D) (X' := fun i => modular_subtraction (X i) (D i)) hXD (pairwise_independence_bilinear hXD)
    (fun _ => -1) (fun _ => Or.inr rfl) h_norm_sq_bound_4
  have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos h_z_nonneg k) (pow_le_pow_left₀ h_z_nonneg.le h_ez_le_et k)
  calc _ ≤ _ := E.S.res.dist_nonexpanding_under _ _
    _ ≤ _ := h_approx_cond_14
    _ ≤ _ := h_ramification_tower

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
