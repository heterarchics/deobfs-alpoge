module
public import Proofs.sieve_weighted_indicator
public import Proofs.rational_approximation_bounds_2
public import Proofs.equidistribution_error_bound
public import Proofs.crt_fiber_bijection
public import Proofs.perm_group_action_commutes
public import Proofs.group_action_independence
public import Proofs.sieve_projection_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem equidistribution_bound_sieve_approximation (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ)
    (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hyR : matrix_word_data.shift_invariance_bounds y sc.G sc.G o)
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_y_witness : ∀ P, Eqv (yp P))
    (hy : approximation_condition_sieve_approximation sc τ' y yp ε) :
    sc.ω.weight_exception_sum_bound (ε + zmod_equidistribution_main.sieve_decay_power sc 1) fun P =>
      ∀ E : product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E → norm_from_origin (proj_onto_set (yp P E)) ≤ ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 1 := by
  classical
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := exists_independent_rename ((∀ α, ZMod (q α)) × (∀ α, ZMod (q α))) (Z := fun _ : product_finite_type => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : product_finite_type → ∀ α, ZMod (q α) := fun o => (Z o).1 with normalized_cross_term
  set X : product_finite_type → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_deriv_continuous
  have h_mul_le_16 : uniform_random_variable fun o => (A o, X o) := one_point_weighted_sum_probabilistic_independence_bounds
  have hX : uniform_random_variable X := pair_independent_snd h_mul_le_16
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (equidistribution_error_bound.approximation_error_bound_equidistribution_error_bound h_y_witness hy)
    (rational_approximation_bounds_3.reduction_norm_bound hT hΛ hX (y.mean X hX) (y.fix X hX) ho (hyR X hX))
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM le_rfl ?_
  rintro P h_weighted_homog_sum ⟨hg, hr⟩ E hE
  obtain ⟨-, E_le_A, combined_approximation_property_number_theoretic_transfer, h_idempotent, -, h_eval_ne_prob, -⟩ := zmod_crt_projection_bijections.decompose_and_bound_collisions ((P : ℕ) ^ sc.n) h_mul_le_16
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y ^ sc.n := (Nat.cast_nonneg _).trans hm
  have integrality_iff_real_cast : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' := fun α => by
    have zero_character_bounded_denominator : (0 : ℝ) < q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ zero_character_bounded_denominator]
    nlinarith [hq α]
  have analytic_action_data_2 : uniform_random_variable combined_approximation_property_number_theoretic_transfer := pair_independent_snd h_idempotent
  have hd := hg X hX combined_approximation_property_number_theoretic_transfer analytic_action_data_2 fun α => (h_eval_ne_prob α).trans (integrality_iff_real_cast α)
  rw [sieve_projection_bounds.equivalence_invariant_under_relabeling (h_y_witness P) hE analytic_action_data_2]
  have h0 : (w.core P).core_morphism_map 0 = 0 := by
    simpa [span_of_finset_pairwise] using additive_combinatorics_sieve.core_linear_map (w.core P) (∅ : Finset Unit) fun _ => 0
  have hn : norm_from_origin (proj_onto_set (yp P combined_approximation_property_number_theoretic_transfer)) = norm_from_origin (proj_onto_set ((w.core P).core_morphism_map (yp P combined_approximation_property_number_theoretic_transfer))) := by
    rw [← additive_combinatorics_sieve.map_commutes_with_additive_combinatorics_sieve_3]
    unfold norm_from_origin
    rw [← h0, (w.core P).core_map_is_isometry.dist_eq]
  rw [hn]
  have hl := weighted_triple_approximation.norm_of_projection_le_self ((w.core P).core_morphism_map (yp P combined_approximation_property_number_theoretic_transfer)) (w.A.field_map P (y.Y X))
  rw [dist_comm] at hd
  linarith

end spectral_character_approximation.normalization_structure
